use std::{any::Any, collections::VecDeque};

use super::{
    SolverConfig, SolverState,
    clause::{Clause, WatchedLiterals},
    conditions,
};
use crate::{
    Candidates, Condition, ConditionId, ConditionalRequirement, DenseIndex, Dependencies,
    DependencyProvider, Requirement, SolverCache, StringId, VariableId, VersionSetId,
    internal::{id::ClauseId, solver_id::SolvableIdOrRoot},
    solver::{
        conditions::{DeferredConjunct, DeferredRequirement, Disjunction},
        decision::Decision,
        variable_map::VariableOrigin,
    },
    solver_id::IdSet,
    utils::IndexedSet,
};
use futures::{
    FutureExt, StreamExt, TryFutureExt, future::LocalBoxFuture, stream::FuturesUnordered,
};
use indexmap::IndexMap;

type PendingTask<'cache, D> = LocalBoxFuture<'cache, Result<TaskResult<'cache, D>, Box<dyn Any>>>;

/// Selects how provider futures are queued. This is deliberately an internal solver detail rather
/// than a capability exposed by [`crate::runtime::AsyncRuntime`].
#[derive(Copy, Clone)]
pub(super) enum FutureQueueMode {
    Immediate,
    PendingCapable,
}

type RequirementCondition<'a, S> = Option<(ConditionId, Vec<Vec<ConjunctData<'a, S>>>)>;

/// Fetches each version set's sorted candidates while avoiding `try_join_all`'s
/// per-future bookkeeping for the overwhelmingly common single-version-set case.
/// Union members remain concurrent for dependency providers whose futures yield.
async fn get_requirement_candidates<D: DependencyProvider>(
    cache: &SolverCache<D>,
    requirement: Requirement,
) -> Result<Vec<&[D::SolvableId]>, Box<dyn Any>> {
    match requirement {
        Requirement::Single(version_set) => Ok(vec![
            cache
                .get_or_cache_sorted_candidates_for_version_set(version_set)
                .await?,
        ]),
        Requirement::Union(version_set_union) => {
            futures::future::try_join_all(
                cache
                    .provider()
                    .version_sets_in_union(version_set_union)
                    .map(|version_set| {
                        cache.get_or_cache_sorted_candidates_for_version_set(version_set)
                    }),
            )
            .await
        }
    }
}

/// An object that is responsible for encoding information from the dependency
/// provider into rules and variables that are used by the solver.
///
/// This type allows concurrency in the dependency provider by concurrently
/// requesting information from the provider. This is achieved by recording all
/// futures in a [`FuturesUnordered`] and processing them as they become
/// available instead of waiting for individual futures to complete and
/// processing their response.
///
/// The encoder itself is completely single threaded (and not `Send`) but the
/// dependency provider is free to spawn tasks on other threads.
pub(crate) struct Encoder<'a, 'cache, D: DependencyProvider> {
    state: &'a mut SolverState<D>,
    cache: &'cache SolverCache<D>,
    config: &'a SolverConfig,
    level: u32,

    /// The dependencies of the root solvable.
    root_dependencies: &'cache Dependencies,

    /// The set of futures that are pending to be resolved.
    pending_futures: FuturesUnordered<PendingTask<'cache, D>>,

    /// A list of clauses that were introduced that are conflicting with the
    /// current state.
    conflicting_clauses: Vec<ClauseId>,

    /// Stores for which packages and solvables we want to add forbid clauses.
    pending_forbid_clauses: IndexMap<D::NameId, Vec<VariableId>, ahash::RandomState>,

    /// Tracks which variables have already been added to
    /// `pending_forbid_clauses` to avoid accumulating millions of duplicate
    /// entries. A variable belongs to exactly one package, so deduplicating
    /// globally is safe.
    forbid_seen: IndexedSet<VariableId>,

    /// Requirements whose candidates this encoder registered as forbid targets.
    forbid_registered_requirements: ahash::HashSet<Requirement>,

    /// Packages whose presence helpers also need links from older variables.
    new_presence_packages: ahash::HashSet<D::NameId>,

    /// Results from futures that completed immediately during `queue_future`.
    pending_results: VecDeque<Result<TaskResult<'cache, D>, Box<dyn Any>>>,

    future_queue_mode: FutureQueueMode,
}

/// The result of a future that was queued for processing.
enum TaskResult<'a, D: DependencyProvider> {
    Dependencies(DependenciesAvailable<'a, D::SolvableId>),
    Candidates(CandidatesAvailable<'a, D>),
    /// The condition data for a conditional requirement is available. The
    /// encoder uses this to decide whether to load the requirement's
    /// candidates eagerly or defer them until the condition fires.
    ConditionData(ConditionDataAvailable<'a, D::SolvableId>),
    /// Remaining implications of a condition that rejected a selected candidate.
    RejectedCondition(&'a [D::SolvableId]),
    RequirementCandidates(RequirementCandidatesAvailable<'a, D>),
    ConstraintCandidates(ConstraintCandidatesAvailable<'a, D::SolvableId>),
}

/// Result of requesting the dependencies for a certain solvable.
struct DependenciesAvailable<'a, S> {
    solvable_id: SolvableIdOrRoot<S>,
    dependencies: &'a Dependencies,
}

/// Results of requesting the candidates for a certain package.
struct CandidatesAvailable<'a, D: DependencyProvider> {
    name_id: D::NameId,
    package_candidates: &'a Candidates<D::SolvableId>,
}

/// Result of querying the condition data for a conditional requirement. The
/// data is split per disjunct of the condition's DNF; each disjunct carries
/// the matching candidates for both the fire check and the requires clause.
struct ConditionDataAvailable<'a, S> {
    solvable_id: SolvableIdOrRoot<S>,
    requirement: ConditionalRequirement,
    condition: ConditionId,
    disjuncts: Vec<DisjunctData<'a, S>>,
}

/// One disjunct of a condition's DNF resolved against the cache: each conjunct
/// has its version set and matching candidates.
struct DisjunctData<'a, S> {
    conjuncts: Vec<ConjunctData<'a, S>>,
}

struct ConjunctData<'a, S> {
    /// The version set whose candidates make this conjunct hold.
    version_set: VersionSetId,
    /// Candidates of the package matching the conjunct's version set.
    matching: &'a [S],
}

/// Result of querying candidates for a particular requirement.
struct RequirementCandidatesAvailable<'a, D: DependencyProvider> {
    solvable_id: SolvableIdOrRoot<D::SolvableId>,
    requirement: ConditionalRequirement,
    candidates: Vec<&'a [D::SolvableId]>,
    /// The condition data for this requirement, already filtered to the
    /// disjuncts that should be encoded right now. For an unconditional
    /// requirement this is `None`.
    condition: RequirementCondition<'a, D::SolvableId>,
}

/// Result of querying candidates for a particular constraint.
struct ConstraintCandidatesAvailable<'a, S> {
    solvable_id: SolvableIdOrRoot<S>,
    constraint: VersionSetId,
    candidates: &'a [S],
}

/// The minimum number of non-matching candidates a constraint must have before
/// the shared auxiliary variable encoding is used (see
/// [`Encoder::on_constraint_candidates_available`]). Below this, pairwise
/// clauses need at most as many clauses and propagate in a single hop.
const CONSTRAINS_AUX_ENCODING_THRESHOLD: usize = 4;

/// The minimum number of candidates an unconditional requirement must have
/// before the shared gate encoding is used (see [`Encoder::add_shared_requires`]).
/// Below this, re-emitting the small disjunction per requirer is cheaper than
/// the gate variable, its disjunction clause and the extra propagation hop.
const REQUIRES_AUX_ENCODING_THRESHOLD: usize = 4;

impl<'a, 'cache, D: DependencyProvider> Encoder<'a, 'cache, D> {
    pub fn new(
        state: &'a mut SolverState<D>,
        cache: &'cache SolverCache<D>,
        config: &'a SolverConfig,
        root_dependencies: &'cache Dependencies,
        level: u32,
        future_queue_mode: FutureQueueMode,
    ) -> Self {
        Self {
            state,
            cache,
            config,
            root_dependencies,
            pending_futures: FuturesUnordered::new(),
            conflicting_clauses: Vec::new(),
            pending_forbid_clauses: IndexMap::default(),
            forbid_seen: IndexedSet::default(),
            forbid_registered_requirements: ahash::HashSet::default(),
            new_presence_packages: ahash::HashSet::default(),
            level,
            pending_results: VecDeque::new(),
            future_queue_mode,
        }
    }

    /// Queue a provider future while avoiding allocation for the default non-yielding runtime.
    ///
    /// In immediate mode, [`FutureExt::now_or_never`] owns the stack future and pins it in place for
    /// its single poll. A ready future is consumed, while a pending future is dropped and causes the
    /// caller's `expect` to panic; it is never moved after being polled. In pending-capable mode the
    /// future must instead be boxed before its first poll, because moving a polled `!Unpin` future
    /// from the stack into the queue would be unsound.
    fn queue_future<F>(&mut self, future: F)
    where
        F: std::future::Future<Output = Result<TaskResult<'cache, D>, Box<dyn Any>>> + 'cache,
    {
        match self.future_queue_mode {
            FutureQueueMode::Immediate => {
                let result = future
                    .now_or_never()
                    .expect("can only use non-yielding futures with the NowOrNeverRuntime");
                self.pending_results.push_back(result);
            }
            FutureQueueMode::PendingCapable => {
                let mut boxed = future.boxed_local();
                match boxed.as_mut().now_or_never() {
                    Some(result) => self.pending_results.push_back(result),
                    None => self.pending_futures.push(boxed),
                }
            }
        }
    }

    /// Encode rules and variables for `root`: the root, or a soft requirement
    /// the solver installs on top of an earlier solution.
    pub async fn encode(
        mut self,
        root: SolvableIdOrRoot<D::SolvableId>,
    ) -> Result<Vec<ClauseId>, Box<dyn Any>> {
        // A soft requirement is installed without a requires clause, so register
        // its forbid-multiple clauses explicitly. Presence helpers are linked
        // separately, including for packages that allow multiple versions.
        if let Some(solvable) = root.solvable() {
            let name_id = self.cache.provider().solvable_name(solvable);
            let variable = self.state.variable_map.intern_solvable(solvable);
            self.register_forbid_target(name_id, variable);
        }
        self.encode_with_deferred([root], Vec::new()).await
    }

    /// Encode rules and variables for the given solvables, additionally
    /// processing deferred conditional requirements whose condition just
    /// fired. Each deferred entry is encoded into a single requires clause,
    /// fetching its requirement candidates lazily.
    pub async fn encode_with_deferred(
        mut self,
        solvable_ids: impl IntoIterator<Item = SolvableIdOrRoot<D::SolvableId>>,
        deferred: Vec<DeferredRequirement<D::SolvableId>>,
    ) -> Result<Vec<ClauseId>, Box<dyn Any>> {
        // Queue the initial solvables for processing.
        for solvable_id in solvable_ids {
            self.queue_solvable(solvable_id);
        }

        // Queue deferred requirements that just had their condition fire.
        for entry in deferred {
            self.queue_deferred_requirement(entry);
        }

        // Process pending work until none remains. Immediately completed
        // futures are drained iteratively rather than recursing through
        // on_task_result -> queue_* -> on_task_result. Each loop iteration
        // drains synchronously-ready results first, then awaits the next
        // truly-async future, so the trailing drain on stream exhaustion
        // happens naturally on the next iteration.
        loop {
            while let Some(result) = self.pending_results.pop_front() {
                self.on_task_result(result?);
            }
            let Some(future_result) = self.pending_futures.next().await else {
                break;
            };
            self.on_task_result(future_result?);
        }

        self.add_pending_forbid_clauses();
        self.add_presence_clauses();

        // A conflicting clause has no valid watches. A restart that keeps the
        // literals falsifying it (the earlier solution of a soft requirement)
        // leaves propagation blind to it, so check it like the clauses whose
        // literals the encoder assigns.
        self.state
            .late_clauses
            .extend_from_slice(&self.conflicting_clauses);

        Ok(self.conflicting_clauses)
    }

    /// Called when the result of a future is available.
    fn on_task_result(&mut self, result: TaskResult<'cache, D>) {
        match result {
            TaskResult::Dependencies(dependencies) => self.on_dependencies_available(dependencies),
            TaskResult::Candidates(candidates) => self.on_candidates_available(candidates),
            TaskResult::ConditionData(data) => self.on_condition_data_available(data),
            TaskResult::RejectedCondition(candidates) => {
                for &candidate in candidates {
                    let gates = self.state.pending_condition_implications.take(candidate);
                    if !gates.is_empty() {
                        let variable = self.state.variable_map.intern_solvable(candidate);
                        for gate in gates {
                            self.add_gate_implication(gate, variable);
                        }
                    }
                }
            }
            TaskResult::RequirementCandidates(candidates) => {
                self.on_requirement_candidates_available(candidates)
            }
            TaskResult::ConstraintCandidates(candidates) => {
                self.on_constraint_candidates_available(candidates)
            }
        }
    }

    /// Called when the dependencies of a solvable are available.
    ///
    /// Iterates over all the requirements and constraints and queues querying
    ///
    /// * the candidates for any new package that was encountered,
    /// * the matching candidates for each requirement,
    /// * the non-matching candidates for each constraint.
    fn on_dependencies_available(
        &mut self,
        DependenciesAvailable {
            solvable_id,
            dependencies,
        }: DependenciesAvailable<'cache, D::SolvableId>,
    ) {
        tracing::trace!(
            "dependencies available for {}",
            solvable_id.display(self.cache.provider()),
        );

        // Extract the dependencies and constraints from the result.
        let (requirements, constraints) = match dependencies {
            Dependencies::Known(deps) => (&deps.requirements, &deps.constrains),
            Dependencies::Unknown(reason) => {
                // If the dependencies are unknown, we add an exclusion clause and stop
                // processing.
                self.add_exclusion_clause(solvable_id, *reason);
                return;
            }
        };

        // Make sure we have all candidates for each package referenced by
        // unconditional requirements and by constraints. Packages reachable
        // *only* through a conditional requirement are not enqueued here;
        // their candidates are loaded lazily in the deferred path once the
        // condition fires (see [`Self::on_condition_data_available`] and
        // [`Self::queue_deferred_requirement`]).
        for version_set_id in requirements
            .iter()
            .filter(|requirement| requirement.condition.is_none())
            .flat_map(|requirement| requirement.requirement.version_sets(self.cache.provider()))
            .chain(constraints.iter().copied())
        {
            let package_name = self.cache.provider().version_set_name(version_set_id);
            self.queue_package(package_name);
        }

        // For each requirement request the matching candidates.
        for requirement in requirements {
            self.queue_conditional_requirement(solvable_id, *requirement);
        }

        // For each constraint, request the candidates that are non-matching
        // the version spec.
        for &constraint in constraints {
            self.queue_constraint(solvable_id, constraint);
        }
    }

    /// Called when all the solvable candidates for a package are available.
    fn on_candidates_available(
        &mut self,
        CandidatesAvailable {
            name_id,
            package_candidates,
        }: CandidatesAvailable<'cache, D>,
    ) {
        tracing::trace!(
            "Package candidates available for {}",
            self.cache.provider().display_name(name_id)
        );

        if package_candidates.allow_multiple {
            self.state.allow_multiple_names.insert(name_id);
        }

        // If there is a locked solvable, forbid all other candidates
        if let Some(locked_solvable_id) = package_candidates.locked {
            self.add_locked_package_clauses(locked_solvable_id, &package_candidates.candidates);
        }

        // Add clauses for externally excluded candidates. A candidate that is
        // already installed, such as a soft requirement, is reported as a
        // conflicting clause.
        for &(solvable, reason) in &package_candidates.excluded {
            self.add_exclusion_clause(solvable.into(), reason);
        }
    }

    /// Called when the candidates for a particular requirement are available.
    fn on_requirement_candidates_available(
        &mut self,
        RequirementCandidatesAvailable {
            solvable_id,
            requirement,
            candidates,
            condition,
        }: RequirementCandidatesAvailable<'cache, D>,
    ) {
        tracing::trace!(
            "Sorted candidates available for {}",
            requirement.requirement.display(self.cache.provider()),
        );

        let variable = self.state.variable_map.intern_solvable_or_root(solvable_id);

        // Note: on the lazy-conditional path the parent may already have been
        // propagated false (e.g. a deferred requirement whose condition fires
        // after the parent was forbidden). The clause is still encoded: the
        // parent's assignment can be backtracked later, and since neither the
        // drained deferred entry nor `clauses_added_for_solvable` is revisited,
        // skipping the clause here would lose it permanently.

        // Get the variables associated with the individual candidates.
        let version_set_variables = self
            .state
            .requirement_to_sorted_candidates
            .get_or_insert_with(requirement.requirement, || {
                candidates
                    .iter()
                    .map(|&candidates| {
                        candidates
                            .iter()
                            .map(|&var| self.state.variable_map.intern_solvable(var))
                            .collect::<Vec<_>>()
                    })
                    .collect::<Vec<_>>()
            });

        // Make sure that for every candidate that we require we also have a forbid
        // clause to force one solvable per package name.
        //
        // We only add these clauses for packages that can actually be selected to
        // reduce the overall number of clauses.
        if self
            .forbid_registered_requirements
            .insert(requirement.requirement)
        {
            for (&candidates, variables) in candidates.iter().zip(version_set_variables.iter()) {
                let Some(&first_solvable) = candidates.first() else {
                    continue;
                };
                let name_id = self.cache.provider().solvable_name(first_solvable);
                debug_assert!(
                    candidates.iter().all(|&solvable| self
                        .cache
                        .provider()
                        .solvable_name(solvable)
                        == name_id),
                    "all candidates in a version set must have the same package name"
                );
                if self.state.allow_multiple_names.contains(name_id) {
                    continue;
                }
                let pending = self.pending_forbid_clauses.entry(name_id).or_default();
                for &variable_id in variables {
                    if self.forbid_seen.insert(variable_id) {
                        pending.push(variable_id);
                    }
                }
            }
        }

        // Queue requesting the dependencies of the candidates as well if they are
        // cheaply available from the dependency provider.
        if self
            .state
            .fully_queued_requirements
            .get(requirement.requirement)
            .is_none()
        {
            let mut all_queued = true;
            for &candidate in candidates.iter().flat_map(|solvables| solvables.iter()) {
                // Pre-check before `queue_solvable` does the same: skips the
                // `are_dependencies_available_for` query and the async closure
                // setup on the hot duplicate path.
                if self
                    .state
                    .clauses_added_for_solvable
                    .contains(SolvableIdOrRoot::from(candidate))
                {
                    continue;
                }
                // If the dependencies are already available for the
                // candidate, queue the candidate for processing.
                if self.cache.are_dependencies_available_for(candidate) {
                    self.queue_solvable(candidate.into())
                } else {
                    all_queued = false;
                }
            }
            if all_queued {
                self.state
                    .fully_queued_requirements
                    .insert(requirement.requirement, ());
            }
        }

        // Determine the disjunctions of all the conditions for this requirement.
        let mut conditions = Vec::with_capacity(condition.as_ref().map_or(0, |(_, dnf)| dnf.len()));
        if let Some((condition, dnf)) = condition {
            for disjunctions in dnf {
                let disjunction_literals: Vec<_> = disjunctions
                    .into_iter()
                    .map(|conjunct| self.condition_variable(conjunct).negative())
                    // The clause already contains ¬parent. A singleton
                    // condition on the parent adds no further restriction.
                    .filter(|literal| literal.variable() != variable)
                    .collect();

                if disjunction_literals.is_empty() {
                    conditions.push(None);
                    continue;
                }

                let disjunction_id = self.state.disjunctions.alloc(Disjunction {
                    literals: disjunction_literals,
                    _condition: condition,
                });
                conditions.push(Some(disjunction_id));
            }
        } else {
            conditions.push(None);
        }

        let candidate_count: usize = candidates.iter().map(|candidates| candidates.len()).sum();

        for condition in conditions {
            // Add the requirements clause
            let no_candidates = candidates.iter().all(|candidates| candidates.is_empty());

            // Shared requires encoding: for an unconditional requirement of a
            // non-root solvable with enough candidates, encode the candidate
            // disjunction once on a shared gate variable and let this requirer
            // imply the gate. Many solvables typically share the same
            // requirement (version set), so this collapses a large number of
            // duplicated giant disjunctions into one disjunction plus a binary
            // implication per requirer. Root requirements stay direct so the
            // decision heuristic can still recognise them as explicit.
            if condition.is_none()
                && !no_candidates
                && !variable.is_root()
                && candidate_count >= REQUIRES_AUX_ENCODING_THRESHOLD
            {
                self.add_shared_requires(variable, requirement.requirement);
                continue;
            }

            let version_set_variables =
                &self.state.requirement_to_sorted_candidates[requirement.requirement];
            let condition_literals =
                condition.map(|id| self.state.disjunctions[id].literals.as_slice());
            let (watched_literals, conflict, kind) = WatchedLiterals::requires(
                variable,
                requirement.requirement,
                version_set_variables.iter().flatten().copied(),
                condition.zip(condition_literals),
                &self.state.decision_tracker,
            );
            let clause_id = self.state.add_clause(watched_literals, kind);

            let names = requirement
                .requirement
                .version_sets(self.cache.provider())
                .map(|version_set| self.cache.provider().version_set_name(version_set));
            self.state.add_requires_clause(
                variable,
                requirement.requirement,
                condition,
                clause_id,
                names,
            );

            if conflict {
                self.conflicting_clauses.push(clause_id);
            } else if no_candidates && condition.is_none() {
                // Add assertions for unit clauses (i.e. those with no matching candidates)
                self.state.negative_assertions.push((variable, clause_id));
            }
        }
    }

    /// Returns a variable implied by any matching candidate. Singletons use
    /// the candidate itself; larger sets share one helper and its implications.
    /// Only fired conditions reach this method, so the set is nonempty.
    /// See [`super::conditions`] for why the reverse implication is unnecessary.
    fn condition_variable(&mut self, conjunct: ConjunctData<'cache, D::SolvableId>) -> VariableId {
        if let [candidate] = conjunct.matching {
            return self.state.variable_map.intern_solvable(*candidate);
        }
        if let Some(&variable) = self.state.condition_variables.get(&conjunct.version_set) {
            return variable;
        }

        // Matching candidates have already populated the package cache. Only
        // inspect it when encoding a fired condition, not for dormant conditions.
        let name = self.cache.provider().version_set_name(conjunct.version_set);
        let candidates = self
            .cache
            .cached_candidates(name)
            .expect("matching candidates require cached package candidates");
        if conjunct.matching.len() == candidates.candidates.len() {
            if let Some(&variable) = self.state.presence_variables.get(&name) {
                return variable;
            }
            let variable = self
                .state
                .variable_map
                .alloc_condition_variable(conjunct.version_set);
            self.state.presence_variables.insert(name, variable);
            self.new_presence_packages.insert(name);
            return variable;
        }

        debug_assert!(!conjunct.matching.is_empty());
        let variable = self
            .state
            .variable_map
            .alloc_condition_variable(conjunct.version_set);
        self.state
            .condition_variables
            .insert(conjunct.version_set, variable);
        for &candidate in conjunct.matching {
            if let Some(candidate_variable) = self.state.variable_map.lookup_solvable(candidate)
                && self
                    .state
                    .decision_tracker
                    .assigned_value(candidate_variable)
                    == Some(true)
            {
                self.add_gate_implication(variable, candidate_variable);
            } else {
                self.state
                    .pending_condition_implications
                    .push(candidate, variable);
            }
        }
        variable
    }

    /// Links package-presence helpers to allocated, enumerated candidates,
    /// including soft requirements and multi-version packages. New helpers also
    /// need older variables; existing helpers only need newly allocated variables.
    fn add_presence_clauses(&mut self) {
        let previous_count = self.state.presence_linked_variables;
        let variable_count = self.state.variable_map.count();
        if !self.state.presence_variables.is_empty() {
            let start = if self.new_presence_packages.is_empty() {
                previous_count
            } else {
                0
            };
            for index in start..variable_count {
                let variable = VariableId::from_index(index);
                if let Some(candidate) = variable.as_solvable(&self.state.variable_map) {
                    let name = self.cache.provider().solvable_name(candidate);
                    if (index >= previous_count || self.new_presence_packages.contains(&name))
                        && let Some(&gate) = self.state.presence_variables.get(&name)
                    {
                        // Explicit soft requests can bypass the provider's
                        // lists. A presence helper requires cached candidates.
                        if self.state.soft_candidates.contains(candidate)
                            && !self
                                .cache
                                .cached_candidates(name)
                                .expect("presence helpers require cached package candidates")
                                .candidates
                                .contains(&candidate)
                        {
                            continue;
                        }
                        self.add_gate_implication(gate, variable);
                    }
                }
            }
        }
        self.state.presence_linked_variables = variable_count;
    }

    /// Encodes an unconditional requirement `parent -> (c1 ∨ ... ∨ cN)` through
    /// a per-requirement gate variable (see
    /// [`super::variable_map::VariableOrigin::RequiresGate`]), so the (often huge)
    /// candidate disjunction is emitted once per requirement instead of once per
    /// requirer:
    ///
    /// - once per requirement: the disjunction `(¬gate ∨ c1 ∨ ... ∨ cN)`;
    /// - once per requirer: the binary implication `(¬parent ∨ gate)`.
    ///
    /// This mirrors the shared-constrains encoding (see
    /// [`Encoder::on_constraint_candidates_available`]).
    fn add_shared_requires(&mut self, parent: VariableId, requirement: Requirement) {
        let gate = match self.state.requires_aux_vars.get(&requirement) {
            Some(&gate) => gate,
            None => {
                let gate = self
                    .state
                    .variable_map
                    .alloc_requires_gate_variable(requirement);
                self.state.requires_aux_vars.insert(requirement, gate);

                // The shared disjunction, encoded as a normal requires clause
                // whose parent is the gate.
                let version_set_variables =
                    &self.state.requirement_to_sorted_candidates[requirement];
                let (watched_literals, conflict, kind) = WatchedLiterals::requires(
                    gate,
                    requirement,
                    version_set_variables.iter().flatten().copied(),
                    None,
                    &self.state.decision_tracker,
                );
                let clause_id = self.state.add_clause(watched_literals, kind);

                let names = requirement
                    .version_sets(self.cache.provider())
                    .map(|version_set| self.cache.provider().version_set_name(version_set));
                self.state
                    .add_requires_clause(gate, requirement, None, clause_id, names);

                // All candidates already false: the disjunction reduces to
                // `¬gate`. The gate is a fresh helper, so just force it false
                // (requirers then propagate false through their implications).
                if conflict {
                    self.state
                        .decision_tracker
                        .try_add_decision(Decision::new(gate, false, clause_id), self.level)
                        .expect("a freshly allocated gate variable cannot already be assigned");
                    self.state.late_clauses.push(clause_id);
                }

                gate
            }
        };

        self.add_gate_implication(gate, parent);
    }

    /// Encodes a solvable's implication to a gate, honoring existing
    /// assignments and retaining the reason for repair after backtracking.
    fn add_gate_implication(&mut self, gate: VariableId, parent: VariableId) {
        // The implication `parent -> gate`, encoded as the binary clause
        // `(gate ∨ ¬parent)` (the `AnyOf` shape).
        let (watched_literals, kind) = WatchedLiterals::any_of(gate, parent);
        let clause_id = self.state.add_clause(watched_literals, kind);

        // Honor assignments already made for either end of the implication.
        let parent_value = self.state.decision_tracker.assigned_value(parent);
        let gate_value = self.state.decision_tracker.assigned_value(gate);
        if parent_value == Some(true) || gate_value == Some(false) {
            self.state.late_clauses.push(clause_id);
        }
        let forced = match (parent_value, gate_value) {
            (Some(true), Some(false)) => {
                // The requirer is installed but the gate is already false.
                self.conflicting_clauses.push(clause_id);
                // Reject the remaining matching candidates together after
                // backtracking, rather than rediscovering this conflict once
                // per version. Matching candidates are already cached.
                // Presence helpers already link every allocated candidate.
                if let VariableOrigin::Condition(version_set) = self.state.variable_map.origin(gate)
                    && self
                        .state
                        .presence_variables
                        .get(&self.cache.provider().version_set_name(version_set))
                        != Some(&gate)
                {
                    let cache = self.cache;
                    self.queue_future(async move {
                        Ok(TaskResult::RejectedCondition(
                            cache.get_or_cache_matching_candidates(version_set).await?,
                        ))
                    });
                }
                return;
            }
            (Some(true), None) => Some(Decision::new(gate, true, clause_id)),
            (None, Some(false)) => Some(Decision::new(parent, false, clause_id)),
            (Some(false), Some(true) | Some(false) | None)
            | (Some(true), Some(true))
            | (None, Some(true) | None) => None,
        };
        if let Some(decision) = forced {
            self.state
                .decision_tracker
                .try_add_decision(decision, self.level)
                .expect("we checked that the variable is not yet assigned");
        }
    }

    /// Called when the candidates for a particular constraint are available.
    fn on_constraint_candidates_available(
        &mut self,
        ConstraintCandidatesAvailable {
            solvable_id,
            constraint,
            candidates,
        }: ConstraintCandidatesAvailable<'cache, D::SolvableId>,
    ) {
        tracing::trace!(
            "non matching candidates available for {} {}",
            self.cache
                .provider()
                .display_name(self.cache.provider().version_set_name(constraint)),
            self.cache.provider().display_version_set(constraint),
        );

        let variable = self.state.variable_map.intern_solvable_or_root(solvable_id);

        // Whether the constraining solvable is itself one of the forbidden
        // (non-matching) candidates: i.e. it conflicts with a capability it
        // also provides (a self-conflict).
        let self_conflict = candidates
            .iter()
            .any(|&c| SolvableIdOrRoot::from(c) == solvable_id);

        if candidates.len() < CONSTRAINS_AUX_ENCODING_THRESHOLD {
            // Pairwise encoding: one (¬parent ∨ ¬candidate) clause per
            // excluded candidate, skipping the parent itself.
            self.add_constrains_pairwise_for_parent(variable, solvable_id, constraint, candidates);
            if self_conflict && self.config.forbid_self_conflicts {
                self.add_self_conflict_clause(variable, constraint);
            }
            return;
        }

        // Shared encoding: the (¬candidate ∨ aux) clauses are emitted once per
        // version set, each non-self parent only adds a single (¬parent ∨ ¬aux)
        // clause.
        //
        // The aux variable means "some forbidden candidate of this constraint
        // is installed" and MUST be defined over *all* candidates, so its
        // meaning does not depend on which parent happens to build it. Skipping
        // a candidate here (e.g. a self-conflicting parent) would both leave
        // that candidate un-forbidden for every *other* parent and make every
        // other self-conflicting provider that reuses the aux uninstallable.
        let aux_variable = match self.state.constrains_aux_vars.get(&constraint) {
            Some(&aux_variable) => aux_variable,
            None => {
                let aux_variable = self
                    .state
                    .variable_map
                    .alloc_constrains_violation_variable(constraint);
                self.state
                    .constrains_aux_vars
                    .insert(constraint, aux_variable);

                for &forbidden_candidate in candidates {
                    let forbidden_candidate_var =
                        self.state.variable_map.intern_solvable(forbidden_candidate);
                    let (watched_literals, kind) = WatchedLiterals::constrains_excluded(
                        forbidden_candidate_var,
                        aux_variable,
                        constraint,
                    );
                    let clause_id = self.state.add_clause(watched_literals, kind);

                    // An already installed candidate must propagate
                    // immediately so the parent clause below observes the
                    // violation, just like the pairwise encoding does.
                    if self
                        .state
                        .decision_tracker
                        .assigned_value(forbidden_candidate_var)
                        == Some(true)
                    {
                        self.state
                            .decision_tracker
                            .try_add_decision(
                                Decision::new(aux_variable, true, clause_id),
                                self.level,
                            )
                            .expect("a freshly allocated variable cannot be assigned false");
                        self.state.late_clauses.push(clause_id);
                    }
                }

                aux_variable
            }
        };

        // A self-conflicting parent is itself part of the aux definition
        // (parent -> aux), so the shared (parent -> ¬aux) clause would make it
        // uninstallable. Encode such a parent pairwise instead (forbidding the
        // other providers but not itself), or, if self-conflicts are forbidden,
        // mark it uninstallable directly.
        if self_conflict {
            if self.config.forbid_self_conflicts {
                self.add_self_conflict_clause(variable, constraint);
            } else {
                self.add_constrains_pairwise_for_parent(
                    variable,
                    solvable_id,
                    constraint,
                    candidates,
                );
            }
            return;
        }

        let (watched_literals, conflict, kind) = WatchedLiterals::constrains_parent(
            variable,
            aux_variable,
            constraint,
            &self.state.decision_tracker,
        );
        let clause_id = self.state.add_clause(watched_literals, kind);
        if conflict {
            self.conflicting_clauses.push(clause_id);
        }
    }

    /// Emits the pairwise constrains clauses `(¬parent ∨ ¬candidate)` for a
    /// single parent, skipping the parent itself (a self-conflict).
    fn add_constrains_pairwise_for_parent(
        &mut self,
        variable: VariableId,
        solvable_id: SolvableIdOrRoot<D::SolvableId>,
        constraint: VersionSetId,
        candidates: &[D::SolvableId],
    ) {
        for &forbidden_candidate in candidates {
            if SolvableIdOrRoot::from(forbidden_candidate) == solvable_id {
                continue;
            }
            let forbidden_candidate_var =
                self.state.variable_map.intern_solvable(forbidden_candidate);
            let (watched_literals, conflict, kind) = WatchedLiterals::constrains(
                variable,
                forbidden_candidate_var,
                constraint,
                &self.state.decision_tracker,
            );

            let clause_id = self.state.add_clause(watched_literals, kind);

            if conflict {
                self.conflicting_clauses.push(clause_id);
            }
        }
    }

    /// Adds clauses to forbid any other clauses than the locked solvable to be
    /// installed.
    fn add_locked_package_clauses(
        &mut self,
        locked_solvable_id: D::SolvableId,
        all_candidate_ids: &[D::SolvableId],
    ) {
        let locked_solvable_var = self.state.variable_map.intern_solvable(locked_solvable_id);
        for &other_candidate in all_candidate_ids {
            if other_candidate == locked_solvable_id {
                // Don't add a clause for the locked solvable itself
                continue;
            }
            let other_candidate_var = self.state.variable_map.intern_solvable(other_candidate);

            // Allocated the clause for the exclusion
            let (watched_literals, kind) =
                WatchedLiterals::lock(locked_solvable_var, other_candidate_var);
            self.state.add_clause(watched_literals, kind);
        }
    }

    /// Adds a clause to exclude a particular solvable
    fn add_exclusion_clause(
        &mut self,
        solvable_id: SolvableIdOrRoot<D::SolvableId>,
        reason: StringId,
    ) {
        let variable = self.state.variable_map.intern_solvable_or_root(solvable_id);

        // Allocate a clause for the exclusion
        let (watched_literals, kind) = WatchedLiterals::exclude(variable, reason);
        let clause_id = self.state.add_clause(watched_literals, kind);

        // Exclusions are negative assertions, tracked outside the watcher
        self.state.negative_assertions.push((variable, clause_id));

        // If the clause is already conflicting, e.g. we already decided that this
        // solvable must be installed, we add it to the list for later processing
        if self.state.decision_tracker.assigned_value(variable) == Some(true) {
            self.conflicting_clauses.push(clause_id)
        }
    }

    /// Adds a unary constrains clause that forbids a solvable that conflicts
    /// with something it also provides (a self-conflict).
    fn add_self_conflict_clause(&mut self, variable: VariableId, constraint: VersionSetId) {
        let kind = Clause::Constrains(variable, variable, constraint);
        let clause_id = self.state.add_clause(None, kind);

        self.state.negative_assertions.push((variable, clause_id));

        if self.state.decision_tracker.assigned_value(variable) == Some(true) {
            self.conflicting_clauses.push(clause_id);
        }
    }

    /// Enqueues retrieving the dependencies for a solvable.
    ///
    /// This method requests the dependencies for the given solvable in an
    /// async fashion and does not process the result itself. Instead, the
    /// future is queued for processing. When the future returns its result is
    /// processed by the [`Self::on_dependencies_available`] function.
    fn queue_solvable(&mut self, solvable_id: SolvableIdOrRoot<D::SolvableId>) {
        // Dependencies may have been prefetched before selection. Condition
        // implications must still be emitted when this candidate is selected.
        if let Some(candidate) = solvable_id.solvable()
            && self
                .state
                .pending_condition_implications
                .contains(candidate)
            && let Some(variable) = self.state.variable_map.lookup_solvable(candidate)
            && self.state.decision_tracker.assigned_value(variable) == Some(true)
        {
            let gates = self.state.pending_condition_implications.take(candidate);
            for gate in gates {
                self.add_gate_implication(gate, variable);
            }
        }

        // Early out if the solvable has already been processed
        if !self.state.clauses_added_for_solvable.insert(solvable_id) {
            return;
        }

        let cache = self.cache;
        let root_dependencies = self.root_dependencies;
        self.queue_future(async move {
            let dependencies = match solvable_id.solvable() {
                None => root_dependencies,
                Some(solvable_id) => cache.get_or_cache_dependencies(solvable_id).await?,
            };
            Ok(TaskResult::Dependencies(DependenciesAvailable {
                solvable_id,
                dependencies,
            }))
        });
    }

    /// Enqueues retrieving all candidates for a particular package name.
    fn queue_package(&mut self, name_id: D::NameId) {
        // Early out if the package has already been processed
        if !self.state.clauses_added_for_package.insert(name_id) {
            return;
        }

        let cache = self.cache;
        self.queue_future(async move {
            let package_candidates = cache.get_or_cache_candidates(name_id).await?;
            Ok(TaskResult::Candidates(CandidatesAvailable {
                name_id,
                package_candidates,
            }))
        });
    }

    /// Enqueues retrieving the candidates for a particular requirement.
    ///
    /// For an unconditional requirement this fetches the requirement
    /// candidates eagerly. For a conditional requirement the condition data is
    /// fetched first; the requirement candidates are only fetched once the
    /// encoder confirms (in [`Self::on_condition_data_available`]) that at
    /// least one disjunct of the condition currently holds. Disjuncts that do
    /// not yet hold are stored in
    /// [`crate::solver::SolverState::deferred_requirements`] and encoded later
    /// when their condition fires.
    fn queue_conditional_requirement(
        &mut self,
        solvable_id: SolvableIdOrRoot<D::SolvableId>,
        requirement: ConditionalRequirement,
    ) {
        match requirement.condition {
            None => self.queue_requirement_candidates(solvable_id, requirement, None),
            Some(condition) => self.queue_condition_data(solvable_id, requirement, condition),
        }
    }

    /// Enqueues fetching the requirement candidates for a (possibly
    /// pre-filtered) conditional requirement and producing a
    /// [`TaskResult::RequirementCandidates`] task result. If `condition_data`
    /// is `Some` the requires clauses are encoded for the provided disjuncts
    /// only.
    fn queue_requirement_candidates(
        &mut self,
        solvable_id: SolvableIdOrRoot<D::SolvableId>,
        requirement: ConditionalRequirement,
        condition_data: RequirementCondition<'cache, D::SolvableId>,
    ) {
        let cache = self.cache;
        self.queue_future(async move {
            let candidates = get_requirement_candidates(cache, requirement.requirement).await?;

            Ok(TaskResult::RequirementCandidates(
                RequirementCandidatesAvailable {
                    solvable_id,
                    requirement,
                    candidates,
                    condition: condition_data,
                },
            ))
        });
    }

    /// Fetches the candidates that can trigger a conditional requirement.
    /// The requirement's own candidates remain deferred until its condition holds.
    fn queue_condition_data(
        &mut self,
        solvable_id: SolvableIdOrRoot<D::SolvableId>,
        requirement: ConditionalRequirement,
        condition: ConditionId,
    ) {
        let cache = self.cache;
        self.queue_future(async move {
            let disjuncts = match cache.provider().resolve_condition(condition) {
                // A single version set needs neither DNF expansion nor queues
                // of concurrent futures to fetch its matching candidates.
                Condition::Requirement(version_set) => vec![DisjunctData {
                    conjuncts: vec![ConjunctData {
                        version_set,
                        matching: cache.get_or_cache_matching_candidates(version_set).await?,
                    }],
                }],
                Condition::Binary(..) => {
                    let dnf = conditions::convert_conditions_to_dnf(condition, cache.provider());
                    futures::future::try_join_all(dnf.into_iter().map(|cnf| {
                        futures::future::try_join_all(cnf.into_iter().map(
                            |version_set| async move {
                                let matching =
                                    cache.get_or_cache_matching_candidates(version_set).await?;
                                Ok::<_, Box<dyn Any>>(ConjunctData {
                                    version_set,
                                    matching,
                                })
                            },
                        ))
                        .map_ok(|conjuncts| DisjunctData { conjuncts })
                    }))
                    .await?
                }
            };

            Ok(TaskResult::ConditionData(ConditionDataAvailable {
                solvable_id,
                requirement,
                condition,
                disjuncts,
            }))
        });
    }

    /// Called when the condition data for a conditional requirement has been
    /// resolved. Decides which disjuncts of the condition currently hold; for
    /// each holding disjunct the encoder will fetch the requirement
    /// candidates and emit the requires clause eagerly, and for each
    /// non-holding disjunct an entry is pushed onto
    /// [`crate::solver::SolverState::deferred_requirements`].
    fn on_condition_data_available(
        &mut self,
        ConditionDataAvailable {
            solvable_id,
            requirement,
            condition,
            disjuncts,
        }: ConditionDataAvailable<'cache, D::SolvableId>,
    ) {
        tracing::trace!(
            "condition data available for {} (condition: {:?})",
            requirement.requirement.display(self.cache.provider()),
            condition,
        );

        // Partition disjuncts into "firing now" (encode eagerly) and "deferred"
        // (push onto the deferred map).
        let mut fired = Vec::new();
        let mut deferred_entries: Vec<DeferredRequirement<D::SolvableId>> = Vec::new();
        for disjunct in disjuncts {
            let holds = disjunct.conjuncts.iter().all(|conjunct| {
                conjunct
                    .matching
                    .iter()
                    .any(|&s| self.state.is_positively_decided(s))
            });

            if holds {
                fired.push(disjunct.conjuncts);
            } else {
                let deferred_disjunct = disjunct
                    .conjuncts
                    .iter()
                    .map(|conjunct| DeferredConjunct {
                        version_set: conjunct.version_set,
                        matching: conjunct.matching.to_vec(),
                    })
                    .collect();
                deferred_entries.push(DeferredRequirement {
                    solvable_id,
                    requirement,
                    condition,
                    disjunct: deferred_disjunct,
                });
            }
        }

        for entry in deferred_entries {
            self.state.push_deferred(entry);
        }

        if !fired.is_empty() {
            // The requirement is now being encoded; make sure its referenced
            // packages have their candidates available so that locked /
            // excluded clauses are emitted as on the eager path.
            for version_set in requirement.requirement.version_sets(self.cache.provider()) {
                let package_name = self.cache.provider().version_set_name(version_set);
                self.queue_package(package_name);
            }
            self.queue_requirement_candidates(solvable_id, requirement, Some((condition, fired)));
        }
    }

    /// Enqueues the future that fetches requirement candidates for a deferred
    /// requirement and emits a single requires clause for the disjunct that
    /// just fired. Used during the solver loop's drain step.
    fn queue_deferred_requirement(&mut self, deferred: DeferredRequirement<D::SolvableId>) {
        let DeferredRequirement {
            solvable_id,
            requirement,
            condition,
            disjunct,
        } = deferred;
        let cache = self.cache;

        // The requirement is now being encoded; make sure its referenced
        // packages have their candidates available so that locked / excluded
        // clauses are emitted as on the eager path.
        for version_set in requirement.requirement.version_sets(cache.provider()) {
            let package_name = cache.provider().version_set_name(version_set);
            self.queue_package(package_name);
        }

        self.queue_future(async move {
            // Re-fetch the matching candidates for each conjunct of the
            // disjunct. These are cache hits because they were fetched when
            // the requirement was first deferred.
            let condition_data =
                futures::future::try_join_all(disjunct.into_iter().map(|conjunct| async move {
                    let version_set = conjunct.version_set;
                    let matching = cache.get_or_cache_matching_candidates(version_set).await?;
                    Ok::<_, Box<dyn Any>>(ConjunctData {
                        version_set,
                        matching,
                    })
                }))
                .await?;

            let candidates = get_requirement_candidates(cache, requirement.requirement).await?;

            Ok(TaskResult::RequirementCandidates(
                RequirementCandidatesAvailable {
                    solvable_id,
                    requirement,
                    candidates,
                    condition: Some((condition, vec![condition_data])),
                },
            ))
        });
    }

    /// Enqueues retrieving the candidates for a particular constraint. These
    /// are the candidates that do *not* match the version set.
    fn queue_constraint(
        &mut self,
        solvable_id: SolvableIdOrRoot<D::SolvableId>,
        constraint: VersionSetId,
    ) {
        let cache = self.cache;
        self.queue_future(async move {
            let non_matching_candidates = cache
                .get_or_cache_non_matching_candidates(constraint)
                .await?;
            Ok(TaskResult::ConstraintCandidates(
                ConstraintCandidatesAvailable {
                    solvable_id,
                    constraint,
                    candidates: non_matching_candidates,
                },
            ))
        });
    }

    /// Record `variable` as a candidate for a forbid-multiple clause under
    /// `name_id`. Returns silently if the variable has already been registered;
    /// see [`Self::forbid_seen`] for why globally-deduplicating is safe.
    /// Also skips registration for packages that allow multiple versions.
    fn register_forbid_target(&mut self, name_id: D::NameId, variable: VariableId) {
        if self.state.allow_multiple_names.contains(name_id) {
            return;
        }
        if self.forbid_seen.insert(variable) {
            self.pending_forbid_clauses
                .entry(name_id)
                .or_default()
                .push(variable);
        }
    }

    /// Add forbid clauses for solvables that we discovered as reachable from a
    /// requires clause.
    ///
    /// The number of forbid clauses for a package is O(n log n) so we only add
    /// clauses for the packages that are reachable from a requirement as an
    /// optimization.
    fn add_pending_forbid_clauses(&mut self) {
        for (name_id, candidate_var) in std::mem::take(&mut self.pending_forbid_clauses)
            .into_iter()
            .flat_map(|(name_id, candidate_vars)| {
                candidate_vars
                    .into_iter()
                    .map(move |candidate_var| (name_id, candidate_var))
            })
        {
            // Add forbid constraints for this solvable on all other
            // solvables that have been visited already for the same
            // version set name.
            let mut other_solvables = self
                .state
                .at_most_one_trackers
                .remove(&name_id)
                .unwrap_or_default();
            other_solvables.add(
                candidate_var,
                |a, b, positive| {
                    let literal_b = if positive { b.positive() } else { b.negative() };
                    let literal_a = a.negative();
                    let (watched_literals, kind) =
                        WatchedLiterals::forbid_multiple(a, literal_b, name_id);
                    // Inlined `add_clause`: `other_solvables` (above) holds a
                    // mutable borrow of `at_most_one_trackers`, so we cannot
                    // call `self.state.add_clause(..)` here.
                    let clause_id = self.state.clauses.alloc(watched_literals, kind);
                    if let Some(wl) =
                        self.state.clauses.watched_literals[clause_id.to_index()].as_mut()
                    {
                        self.state.watches.start_watching(wl, clause_id);
                    }

                    // Add a decision if a decision has already been made for one of the literals.
                    let value_a = literal_a.eval(self.state.decision_tracker.map());
                    let value_b = literal_b.eval(self.state.decision_tracker.map());
                    if value_a == Some(false) || value_b == Some(false) {
                        self.state.late_clauses.push(clause_id);
                    }
                    let set_literal = match (value_a, value_b) {
                        (Some(false), None) => Some(literal_b),
                        (None, Some(false)) => Some(literal_a),
                        (Some(false), Some(false)) => {
                            // Both solvables are already decided true, but the
                            // forbid clause that would have prevented this didn't
                            // exist yet (it's being created right now). Report it
                            // as a conflict so the solver can backtrack.
                            self.conflicting_clauses.push(clause_id);
                            return;
                        }
                        _ => None,
                    };
                    if let Some(literal) = set_literal {
                        self.state
                            .decision_tracker
                            .try_add_decision(
                                Decision::new(
                                    literal.variable(),
                                    literal.satisfying_value(),
                                    clause_id,
                                ),
                                self.level,
                            )
                            .expect("we checked that there is no value yet");
                    }
                },
                || {
                    self.state
                        .variable_map
                        .alloc_forbid_multiple_variable(name_id)
                },
            );
            self.state
                .at_most_one_trackers
                .insert(name_id, other_solvables);
        }
    }
}
