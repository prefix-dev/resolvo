//! Types to examine why a problem was unsatisfiable, and to report the causes
//! to the user.

use std::{collections::HashSet, fmt, fmt::Formatter, hash::Hash, rc::Rc};

use ahash::HashMap;
use itertools::Itertools;
use petgraph::{
    Direction,
    graph::{DiGraph, EdgeIndex, EdgeReference, NodeIndex},
    visit::{Bfs, DfsPostOrder, EdgeRef},
};

use crate::{
    DenseIndex, DependencyProvider, Interner, NameId, Requirement, SolvableId, SolverId, StringId,
    VariableId, VersionSetId,
    internal::{id::ClauseId, solver_id::SolvableIdOrRoot},
    runtime::AsyncRuntime,
    solver::{Solver, clause::Clause, variable_map::VariableOrigin},
};

/// Represents the cause of the solver being unable to find a solution
#[derive(Debug)]
pub struct Conflict {
    /// The clauses involved in an unsatisfiable conflict
    clauses: Vec<ClauseId>,
}

impl Conflict {
    pub(crate) fn default() -> Self {
        Self {
            clauses: Vec::new(),
        }
    }

    pub(crate) fn add_clause(&mut self, clause_id: ClauseId) {
        if !self.clauses.contains(&clause_id) {
            self.clauses.push(clause_id);
        }
    }

    /// Generates a graph representation of the conflict (see [`ConflictGraph`]
    /// for details)
    pub fn graph<D: DependencyProvider, RT: AsyncRuntime>(
        &self,
        solver: &Solver<D, RT>,
    ) -> ConflictGraph<D::SolvableId> {
        let state = &solver.state;

        let mut graph =
            DiGraph::<ConflictNode<D::SolvableId>, ConflictEdge<D::SolvableId>>::default();
        let mut nodes: HashMap<SolvableIdOrRoot<D::SolvableId>, NodeIndex> = HashMap::default();
        let mut excluded_nodes: HashMap<StringId, NodeIndex> = HashMap::default();

        let root_node = Self::add_node(&mut graph, &mut nodes, SolvableIdOrRoot::root());
        let unresolved_node = graph.add_node(ConflictNode::UnresolvedDependency);
        // Candidates of each name that take part in a "forbid multiple
        // instances" conflict, in clause order. Edges are added after all
        // clauses are known, so the blame does not depend on clause order.
        let mut forbid_groups: HashMap<D::NameId, Vec<NodeIndex>> = HashMap::default();

        // The shared constrains encoding splits each (parent, excluded
        // candidate) pair over two clauses linked by an auxiliary variable.
        // Collect both sides per auxiliary variable so the original
        // `parent -> candidate` edges can be reconstructed in the loop below.
        let mut constrains_aux_parents: HashMap<VariableId, Vec<SolvableIdOrRoot<D::SolvableId>>> =
            HashMap::default();
        let mut constrains_aux_candidates: HashMap<
            VariableId,
            Vec<SolvableIdOrRoot<D::SolvableId>>,
        > = HashMap::default();
        for clause_id in &self.clauses {
            match state.clauses.kinds[clause_id.to_index()] {
                Clause::ConstrainsParent(parent, aux, _) => {
                    let parent = parent
                        .as_solvable_or_root(&state.variable_map)
                        .expect("constrains parents are solvables or root");
                    constrains_aux_parents.entry(aux).or_default().push(parent);
                }
                Clause::ConstrainsExcluded(candidate, aux, _) => {
                    let candidate = candidate
                        .as_solvable_or_root(&state.variable_map)
                        .expect("excluded candidates are solvables");
                    constrains_aux_candidates
                        .entry(aux)
                        .or_default()
                        .push(candidate);
                }
                _ => {}
            }
        }

        // If only one side of a chain is part of the conflict, recover the
        // other side from the assignment reason of the auxiliary variable.
        let reason_clause = |aux: VariableId| {
            state
                .decision_tracker
                .find_clause_for_assignment(aux)
                .map(|clause_id| state.clauses.kinds[clause_id.to_index()])
        };
        for &aux in constrains_aux_parents.keys() {
            if constrains_aux_candidates.contains_key(&aux) {
                continue;
            }
            if let Some(Clause::ConstrainsExcluded(candidate, _, _)) = reason_clause(aux) {
                let candidate = candidate
                    .as_solvable_or_root(&state.variable_map)
                    .expect("excluded candidates are solvables");
                constrains_aux_candidates.insert(aux, vec![candidate]);
            }
        }
        for &aux in constrains_aux_candidates.keys() {
            if constrains_aux_parents.contains_key(&aux) {
                continue;
            }
            if let Some(Clause::ConstrainsParent(parent, _, _)) = reason_clause(aux) {
                let parent = parent
                    .as_solvable_or_root(&state.variable_map)
                    .expect("constrains parents are solvables or root");
                constrains_aux_parents.insert(aux, vec![parent]);
            }
        }

        // The shared requires encoding links a requirer to its candidate
        // disjunction through a gate variable: a binary `AnyOf(gate, parent)`
        // clause per requirer plus one `Requires(gate, ..)` disjunction. Collect
        // the requirers per gate so the original `parent -> candidate` edges can
        // be reconstructed when the gate's `Requires` clause is processed below.
        let mut requires_gate_parents: HashMap<VariableId, Vec<SolvableIdOrRoot<D::SolvableId>>> =
            HashMap::default();
        for clause_id in &self.clauses {
            if let Clause::AnyOf(selected, parent) = state.clauses.kinds[clause_id.to_index()] {
                if matches!(
                    state.variable_map.origin(selected),
                    VariableOrigin::RequiresGate(_)
                ) {
                    if let Some(parent) = parent.as_solvable_or_root(&state.variable_map) {
                        requires_gate_parents
                            .entry(selected)
                            .or_default()
                            .push(parent);
                    }
                }
            }
        }
        // If a gate is part of the conflict but its requirer's implication
        // clause is not, recover the requirer from the gate's assignment reason.
        for clause_id in &self.clauses {
            if let Clause::Requires(gate, _, _) = state.clauses.kinds[clause_id.to_index()] {
                if matches!(
                    state.variable_map.origin(gate),
                    VariableOrigin::RequiresGate(_)
                ) && !requires_gate_parents.contains_key(&gate)
                {
                    if let Some(Clause::AnyOf(_, parent)) = reason_clause(gate) {
                        if let Some(parent) = parent.as_solvable_or_root(&state.variable_map) {
                            requires_gate_parents.insert(gate, vec![parent]);
                        }
                    }
                }
            }
        }

        // Avoids adding the same edge once for each side of a chain.
        type ConstrainsEdge<S> = (SolvableIdOrRoot<S>, SolvableIdOrRoot<S>, VersionSetId);
        let mut constrains_edges: HashSet<ConstrainsEdge<D::SolvableId>> = HashSet::new();

        for clause_id in &self.clauses {
            let clause = &state.clauses.kinds[clause_id.to_index()];
            match clause {
                Clause::InstallRoot => (),
                Clause::Excluded(solvable, reason) => {
                    tracing::trace!("{solvable:?} is excluded");
                    let solvable = solvable
                        .as_solvable(&state.variable_map)
                        .expect("only solvables can be excluded");

                    let package_node = Self::add_node(&mut graph, &mut nodes, solvable.into());
                    let excluded_node = excluded_nodes
                        .entry(*reason)
                        .or_insert_with(|| graph.add_node(ConflictNode::Excluded(*reason)));

                    graph.add_edge(
                        package_node,
                        *excluded_node,
                        ConflictEdge::Conflict(ConflictCause::Excluded),
                    );
                }
                Clause::Learnt(..) => unreachable!(),
                &Clause::Requires(package_id, _condition, version_set_id) => {
                    // The requiring solvable(s). With the shared requires
                    // encoding the clause's parent is a gate variable; expand it
                    // to the real requirers reconstructed above. A direct
                    // requires clause has a single solvable/root parent.
                    let parents: Vec<SolvableIdOrRoot<D::SolvableId>> =
                        match package_id.as_solvable_or_root(&state.variable_map) {
                            Some(solvable) => vec![solvable],
                            None => requires_gate_parents
                                .get(&package_id)
                                .cloned()
                                .unwrap_or_default(),
                        };

                    let candidates = solver.async_runtime.block_on(solver.cache.get_or_cache_sorted_candidates(version_set_id)).unwrap_or_else(|_| {
                        unreachable!("The version set was used in the solver, so it must have been cached. Therefore cancellation is impossible here and we cannot get an `Err(...)`")
                    });

                    for parent in parents {
                        let package_node = Self::add_node(&mut graph, &mut nodes, parent);
                        if candidates.is_empty() {
                            tracing::trace!(
                                "{parent:?} requires {version_set_id:?}, which has no candidates"
                            );
                            graph.add_edge(
                                package_node,
                                unresolved_node,
                                ConflictEdge::Requires(version_set_id),
                            );
                        } else {
                            for &candidate_id in candidates {
                                tracing::trace!("{parent:?} requires {candidate_id:?}");

                                let candidate_node =
                                    Self::add_node(&mut graph, &mut nodes, candidate_id.into());
                                graph.add_edge(
                                    package_node,
                                    candidate_node,
                                    ConflictEdge::Requires(version_set_id),
                                );
                            }
                        }
                    }
                }
                &Clause::Lock(locked, forbidden) => {
                    let locked_solvable = locked
                        .as_solvable(&state.variable_map)
                        .expect("only solvables can be excluded");
                    let forbidden_solvable = forbidden
                        .as_solvable(&state.variable_map)
                        .expect("only solvables can be excluded");
                    let node2_id =
                        Self::add_node(&mut graph, &mut nodes, forbidden_solvable.into());
                    let conflict = ConflictCause::Locked(locked_solvable);
                    graph.add_edge(root_node, node2_id, ConflictEdge::Conflict(conflict));
                }
                &Clause::ForbidMultipleInstances(instance1_id, instance2_id, _) => {
                    let solvable1 = instance1_id
                        .as_solvable_or_root(&state.variable_map)
                        .expect("only solvables can be excluded");
                    let node1_id = Self::add_node(&mut graph, &mut nodes, solvable1);

                    let VariableOrigin::ForbidMultiple(name) =
                        state.variable_map.origin(instance2_id.variable())
                    else {
                        unreachable!("expected only forbid variables")
                    };

                    let group = forbid_groups.entry(name).or_default();
                    if !group.contains(&node1_id) {
                        group.push(node1_id);
                    }
                }
                &Clause::Constrains(package_id, dep_id, version_set_id) => {
                    let package_solvable = package_id
                        .as_solvable_or_root(&state.variable_map)
                        .expect("only solvables can be excluded");
                    let dependency_solvable = dep_id
                        .as_solvable_or_root(&state.variable_map)
                        .expect("only solvables can be excluded");

                    let package_node = Self::add_node(&mut graph, &mut nodes, package_solvable);
                    let dep_node = Self::add_node(&mut graph, &mut nodes, dependency_solvable);

                    graph.add_edge(
                        package_node,
                        dep_node,
                        ConflictEdge::Conflict(ConflictCause::Constrains(version_set_id)),
                    );
                }
                &Clause::ConstrainsParent(package_id, aux, version_set_id) => {
                    let package_solvable = package_id
                        .as_solvable_or_root(&state.variable_map)
                        .expect("constrains parents are solvables or root");

                    let Some(candidates) = constrains_aux_candidates.get(&aux) else {
                        continue;
                    };

                    for &dependency_solvable in candidates {
                        if !constrains_edges.insert((
                            package_solvable,
                            dependency_solvable,
                            version_set_id,
                        )) {
                            continue;
                        }

                        let package_node = Self::add_node(&mut graph, &mut nodes, package_solvable);
                        let dep_node = Self::add_node(&mut graph, &mut nodes, dependency_solvable);

                        graph.add_edge(
                            package_node,
                            dep_node,
                            ConflictEdge::Conflict(ConflictCause::Constrains(version_set_id)),
                        );
                    }
                }
                &Clause::ConstrainsExcluded(dep_id, aux, version_set_id) => {
                    let dependency_solvable = dep_id
                        .as_solvable_or_root(&state.variable_map)
                        .expect("excluded candidates are solvables");

                    let Some(parents) = constrains_aux_parents.get(&aux) else {
                        continue;
                    };

                    for &package_solvable in parents {
                        if !constrains_edges.insert((
                            package_solvable,
                            dependency_solvable,
                            version_set_id,
                        )) {
                            continue;
                        }

                        let package_node = Self::add_node(&mut graph, &mut nodes, package_solvable);
                        let dep_node = Self::add_node(&mut graph, &mut nodes, dependency_solvable);

                        graph.add_edge(
                            package_node,
                            dep_node,
                            ConflictEdge::Conflict(ConflictCause::Constrains(version_set_id)),
                        );
                    }
                }
                Clause::AnyOf(selected, _variable) => {
                    // No edge: at-least-one `AnyOf` clauses can never be false
                    // (the selected variable is only ever propagated true), and
                    // requires-gate implications are represented by the
                    // `parent -> candidate` edges drawn from the gate's
                    // `Requires` clause above.
                    if !matches!(
                        state.variable_map.origin(*selected),
                        VariableOrigin::RequiresGate(_)
                    ) {
                        let decision_map = solver.state.decision_tracker.map();
                        debug_assert_ne!(selected.positive().eval(decision_map), Some(false));
                    }
                }
            }
        }

        // Of the versions that cannot be installed together, the one closest
        // to the root is kept and the others are blamed: the version the user
        // asked for most directly is the fixed point of the explanation, and
        // the report shows the chain of dependencies that clashes with it.
        // Of equally close versions, the one the provider prefers is kept, so
        // the blame does not depend on the order of the specs, together with
        // the versions that satisfy the same requirements.
        let depth = Self::requires_depths(&graph, root_node);
        let depth_of = |nx: &NodeIndex| depth.get(nx).copied().unwrap_or(usize::MAX);
        for group in forbid_groups.into_values() {
            let Some(closest_depth) = group.iter().map(depth_of).min() else {
                continue;
            };
            let mut closest: Vec<D::SolvableId> = group
                .iter()
                .filter(|nx| depth_of(nx) == closest_depth)
                .filter_map(|&nx| graph[nx].solvable())
                .collect();
            solver.async_runtime.block_on(
                solver
                    .provider()
                    .sort_candidates(&solver.cache, &mut closest),
            );
            let Some(kept) = closest
                .first()
                .and_then(|&solvable| nodes.get(&SolvableIdOrRoot::from(solvable)))
                .copied()
            else {
                continue;
            };
            // The requirements that bring the kept version closest to the
            // root. Every other version that satisfies all of them is just as
            // much what the user asked for, so it is kept too instead of being
            // reported as a conflict with the preferred one.
            let shortest_requirements: Vec<_> = graph
                .edges_directed(kept, Direction::Incoming)
                .filter(|e| depth_of(&e.source()).checked_add(1) == Some(closest_depth))
                .filter_map(|e| e.weight().try_requires().map(|r| (e.source(), r)))
                .collect();
            let satisfies_all = |nx: NodeIndex| {
                shortest_requirements.iter().all(|&(parent, requirement)| {
                    graph
                        .edges_connecting(parent, nx)
                        .any(|e| e.weight().try_requires() == Some(requirement))
                })
            };
            let kept_versions: Vec<_> = group
                .iter()
                .copied()
                .filter(|&nx| nx == kept || satisfies_all(nx))
                .collect();
            for &blamed in group.iter().filter(|nx| !kept_versions.contains(nx)) {
                for &kept in &kept_versions {
                    graph.add_edge(
                        blamed,
                        kept,
                        ConflictEdge::Conflict(ConflictCause::ForbidMultipleInstances),
                    );
                }
            }
        }

        let unresolved_node = if graph
            .edges_directed(unresolved_node, Direction::Incoming)
            .next()
            .is_none()
        {
            graph.remove_node(unresolved_node);
            None
        } else {
            Some(unresolved_node)
        };

        // Sanity check: all nodes are reachable from root
        let mut visited_nodes = HashSet::new();
        let mut bfs = Bfs::new(&graph, root_node);
        while let Some(nx) = bfs.next(&graph) {
            visited_nodes.insert(nx);
        }
        assert_eq!(graph.node_count(), visited_nodes.len());

        ConflictGraph {
            graph,
            root_node,
            unresolved_node,
        }
    }

    /// Distance of each node from the root, following requirements only.
    fn requires_depths<S>(
        graph: &DiGraph<ConflictNode<S>, ConflictEdge<S>>,
        root: NodeIndex,
    ) -> HashMap<NodeIndex, usize> {
        let mut depth = HashMap::default();
        depth.insert(root, 0);
        let mut queue = std::collections::VecDeque::from([root]);
        while let Some(nx) = queue.pop_front() {
            let next = depth[&nx] + 1;
            for e in graph.edges(nx) {
                if matches!(e.weight(), ConflictEdge::Requires(_))
                    && !depth.contains_key(&e.target())
                {
                    depth.insert(e.target(), next);
                    queue.push_back(e.target());
                }
            }
        }
        depth
    }

    fn add_node<S: SolverId>(
        graph: &mut DiGraph<ConflictNode<S>, ConflictEdge<S>>,
        nodes: &mut HashMap<SolvableIdOrRoot<S>, NodeIndex>,
        solvable_id: SolvableIdOrRoot<S>,
    ) -> NodeIndex {
        *nodes
            .entry(solvable_id)
            .or_insert_with(|| graph.add_node(ConflictNode::from_solvable_or_root(solvable_id)))
    }

    /// Display a user-friendly error explaining the conflict
    pub fn display_user_friendly<'a, D: DependencyProvider, RT: AsyncRuntime>(
        &self,
        solver: &'a Solver<D, RT>,
    ) -> DisplayUnsat<'a, D> {
        let graph = self.graph(solver);
        DisplayUnsat::new(
            graph,
            solver.provider(),
            solver.state.unconditional_root_requirements.clone(),
        )
    }

    /// Returns UI-oriented summaries of this conflict.
    ///
    /// Use hints for concise explanations or recovery suggestions. Use
    /// [`Conflict::graph`] when the caller needs the full causal graph.
    ///
    /// Equal hints are coalesced. Hints for direct problem requirements come
    /// first; the remaining order is unspecified. This reconstructs the
    /// conflict graph and may query candidate metadata through the provider.
    ///
    /// IDs are owned by the provider. Resolve them with [`Interner`]:
    ///
    /// ```
    /// # use resolvo::{Interner, conflict::ConflictHint};
    /// # fn describe<I: Interner>(provider: &I, hint: &ConflictHint<I::NameId, I::SolvableId>) -> String {
    /// match hint {
    ///     ConflictHint::PackageUnavailable { name, .. } => {
    ///         format!("unknown package: {}", provider.display_name(*name))
    ///     }
    ///     ConflictHint::AllCandidatesExcluded { requirement, .. } => {
    ///         format!("no usable candidate for {}", requirement.display(provider))
    ///     }
    ///     _ => "resolution failed".to_string(),
    /// }
    /// # }
    pub fn hints<D: DependencyProvider, RT: AsyncRuntime>(
        &self,
        solver: &Solver<D, RT>,
    ) -> Vec<ConflictHint<D::NameId, D::SolvableId>> {
        let provider = solver.provider();
        let conflict_graph = self.graph(solver);
        let graph = &conflict_graph.graph;

        let mut hints: Vec<ConflictHint<D::NameId, D::SolvableId>> = Vec::new();
        let push = |hints: &mut Vec<ConflictHint<D::NameId, D::SolvableId>>, hint| {
            if !hints.contains(&hint) {
                hints.push(hint);
            }
        };

        // Incompatible solvables grouped by name. Insertion order keeps the
        // output deterministic.
        let mut forbidden: Vec<(D::NameId, Vec<D::SolvableId>)> = Vec::new();

        for edge in graph.edge_indices() {
            let (source, target) = graph.edge_endpoints(edge).unwrap();
            match graph[edge] {
                ConflictEdge::Requires(requirement) => {
                    // Requirements with no candidates reach the unresolved sink.
                    if Some(target) != conflict_graph.unresolved_node {
                        continue;
                    }
                    let required_by = match graph[source] {
                        ConflictNode::Root => RequiredBy::Problem,
                        ConflictNode::Solvable(solvable) => RequiredBy::Solvable(solvable),
                        _ => continue,
                    };
                    for version_set in requirement.version_sets(provider) {
                        let hint = classify_missing(solver, requirement, version_set, required_by);
                        push(&mut hints, hint);
                    }
                }
                ConflictEdge::Conflict(ConflictCause::Constrains(constraint)) => {
                    if let ConflictNode::Solvable(constrained_by) = graph[source] {
                        push(
                            &mut hints,
                            ConflictHint::Constrained {
                                constraint,
                                constrained_by,
                            },
                        );
                    }
                }
                ConflictEdge::Conflict(ConflictCause::Locked(locked)) => {
                    push(&mut hints, ConflictHint::Locked { locked });
                }
                ConflictEdge::Conflict(ConflictCause::ForbidMultipleInstances) => {
                    for node in [source, target] {
                        if let ConflictNode::Solvable(solvable) = graph[node] {
                            let name = provider.solvable_name(solvable);
                            match forbidden.iter_mut().find(|(n, _)| *n == name) {
                                Some((_, solvables)) if !solvables.contains(&solvable) => {
                                    solvables.push(solvable)
                                }
                                Some(_) => {}
                                None => forbidden.push((name, vec![solvable])),
                            }
                        }
                    }
                }
                ConflictEdge::Conflict(ConflictCause::Excluded) => {
                    // Excluded candidate. Providers keep excluded candidates in
                    // the candidate list, so the requirement edge points here
                    // instead of at the unresolved sink. Report it only when
                    // every matching candidate was excluded.
                    let ConflictNode::Solvable(candidate) = graph[source] else {
                        continue;
                    };
                    let name = provider.solvable_name(candidate);
                    for incoming in graph.edges_directed(source, Direction::Incoming) {
                        let ConflictEdge::Requires(requirement) = *incoming.weight() else {
                            continue;
                        };
                        let required_by = match graph[incoming.source()] {
                            ConflictNode::Root => RequiredBy::Problem,
                            ConflictNode::Solvable(solvable) => RequiredBy::Solvable(solvable),
                            _ => continue,
                        };
                        for version_set in requirement.version_sets(provider) {
                            if provider.version_set_name(version_set) != name {
                                continue;
                            }
                            if let Some(reasons) = all_candidates_excluded(solver, version_set) {
                                push(
                                    &mut hints,
                                    ConflictHint::AllCandidatesExcluded {
                                        name,
                                        requirement,
                                        version_set,
                                        reasons,
                                        required_by,
                                    },
                                );
                            }
                        }
                    }
                }
            }
        }

        for (name, solvables) in forbidden {
            if solvables.len() > 1 {
                hints.push(ConflictHint::IncompatibleRequests { name, solvables });
            }
        }

        // Top-level request hints first, otherwise stable.
        hints.sort_by_key(|hint| !hint.is_top_level());
        hints
    }
}

/// Classifies a requirement that has no installable candidates into a
/// [`ConflictHint`], distinguishing an unknown package name from a version that
/// does not match and from candidates that were all excluded.
fn classify_missing<D: DependencyProvider, RT: AsyncRuntime>(
    solver: &Solver<D, RT>,
    requirement: Requirement,
    version_set: VersionSetId,
    required_by: RequiredBy<D::SolvableId>,
) -> ConflictHint<D::NameId, D::SolvableId> {
    let provider = solver.provider();
    let name = provider.version_set_name(version_set);
    let candidates = solver
        .async_runtime
        .block_on(solver.cache.get_or_cache_candidates(name))
        .unwrap_or_else(|_| {
            unreachable!("the candidates were used during solving, so they are cached")
        });

    // No solvables for this name at all: the package is unknown.
    if candidates.candidates.is_empty() && candidates.excluded.is_empty() {
        return ConflictHint::PackageUnavailable {
            name,
            requirement,
            required_by,
        };
    }

    // Matching candidates that were excluded outrank a plain version mismatch.
    if !candidates.excluded.is_empty() {
        let excluded_ids: Vec<_> = candidates.excluded.iter().map(|&(id, _)| id).collect();
        let matching_excluded = solver.async_runtime.block_on(provider.filter_candidates(
            &excluded_ids,
            version_set,
            false,
        ));
        if !matching_excluded.is_empty() {
            let reasons = candidates
                .excluded
                .iter()
                .filter(|(id, _)| matching_excluded.contains(id))
                .map(|&(_, reason)| reason)
                .unique()
                .collect();
            return ConflictHint::AllCandidatesExcluded {
                name,
                requirement,
                version_set,
                reasons,
                required_by,
            };
        }
    }

    // The package exists but no version matches the requested range.
    ConflictHint::NoMatchingVersion {
        requirement,
        available: candidates.candidates.clone(),
        required_by,
    }
}

/// Returns the exclusion reasons when every candidate matching the version set
/// was excluded, or `None` when at least one matching candidate was not.
fn all_candidates_excluded<D: DependencyProvider, RT: AsyncRuntime>(
    solver: &Solver<D, RT>,
    version_set: VersionSetId,
) -> Option<Vec<StringId>> {
    let provider = solver.provider();
    let name = provider.version_set_name(version_set);
    let candidates = solver
        .async_runtime
        .block_on(solver.cache.get_or_cache_candidates(name))
        .unwrap_or_else(|_| {
            unreachable!("the candidates were used during solving, so they are cached")
        });
    if candidates.excluded.is_empty() {
        return None;
    }
    let matching = solver
        .async_runtime
        .block_on(solver.cache.get_or_cache_matching_candidates(version_set))
        .unwrap_or_else(|_| {
            unreachable!("the candidates were used during solving, so they are cached")
        });
    if matching.is_empty() {
        return None;
    }

    let excluded: HashSet<_> = candidates.excluded.iter().map(|&(id, _)| id).collect();
    if !matching.iter().all(|id| excluded.contains(id)) {
        return None;
    }

    Some(
        candidates
            .excluded
            .iter()
            .filter(|(id, _)| matching.contains(id))
            .map(|&(_, reason)| reason)
            .unique()
            .collect(),
    )
}

/// A node in the graph representation of a [`Conflict`]
#[derive(Copy, Clone, Eq, PartialEq)]
pub enum ConflictNode<S = SolvableId> {
    /// Node corresponding to the synthetic solver root
    Root,
    /// Node corresponding to a solvable
    Solvable(S),
    /// Node representing a dependency without candidates
    UnresolvedDependency,
    /// Node representing an exclude reason
    Excluded(StringId),
}

impl<S> ConflictNode<S> {
    fn from_solvable_or_root(solvable_id: SolvableIdOrRoot<S>) -> Self {
        match solvable_id {
            SolvableIdOrRoot::Root => Self::Root,
            SolvableIdOrRoot::Solvable(solvable_id) => Self::Solvable(solvable_id),
        }
    }

    fn solvable_or_root(self) -> SolvableIdOrRoot<S> {
        match self {
            ConflictNode::Root => SolvableIdOrRoot::root(),
            ConflictNode::Solvable(solvable_id) => solvable_id.into(),
            ConflictNode::UnresolvedDependency => {
                panic!("expected solvable node, found unresolved dependency")
            }
            ConflictNode::Excluded(_) => {
                panic!("expected solvable node, found excluded node")
            }
        }
    }

    fn solvable(self) -> Option<S> {
        match self {
            ConflictNode::Solvable(solvable_id) => Some(solvable_id),
            ConflictNode::Root | ConflictNode::UnresolvedDependency | ConflictNode::Excluded(_) => {
                None
            }
        }
    }
}

/// An edge in the graph representation of a [`Conflict`]
#[derive(Copy, Clone, Hash, Eq, PartialEq, Ord, PartialOrd)]
pub enum ConflictEdge<S = SolvableId> {
    /// The target node is a candidate for the dependency specified by the
    /// [`Requirement`]
    Requires(Requirement),
    /// The target node is involved in a conflict, caused by `ConflictCause`
    Conflict(ConflictCause<S>),
}

impl<S> ConflictEdge<S> {
    fn try_requires(self) -> Option<Requirement> {
        match self {
            ConflictEdge::Requires(match_spec_id) => Some(match_spec_id),
            ConflictEdge::Conflict(_) => None,
        }
    }

    fn requires(self) -> Requirement {
        match self {
            ConflictEdge::Requires(match_spec_id) => match_spec_id,
            ConflictEdge::Conflict(_) => panic!("expected requires edge, found conflict"),
        }
    }
}

/// Conflict causes
#[derive(Copy, Clone, Hash, Eq, PartialEq, Ord, PartialOrd)]
pub enum ConflictCause<S = SolvableId> {
    /// The solvable is locked
    Locked(S),
    /// The target node is constrained by the specified version set
    Constrains(VersionSetId),
    /// It is forbidden to install multiple instances of the same dependency
    ForbidMultipleInstances,
    /// The node was excluded
    Excluded,
}

/// Origin of a requirement reported by a [`ConflictHint`].
///
/// Match this enum with a fallback arm: new origins may be added.
#[non_exhaustive]
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum RequiredBy<S = SolvableId> {
    /// A direct requirement of the [`Problem`].
    ///
    /// [`Problem`]: crate::Problem
    Problem,
    /// A dependency declared by this solvable.
    Solvable(S),
}

/// A summary returned by [`Conflict::hints`].
///
/// Each variant describes one user-facing cause. The IDs use the provider's
/// types. Match with a fallback arm: new hint kinds may be added.
#[non_exhaustive]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ConflictHint<N = NameId, S = SolvableId> {
    /// No candidate exists for the requested package name.
    PackageUnavailable {
        /// Missing package name.
        name: N,
        /// Requirement that named the package.
        requirement: Requirement,
        /// Source of the requirement.
        required_by: RequiredBy<S>,
    },
    /// Candidates exist, but none satisfies the requirement.
    NoMatchingVersion {
        /// Unsatisfied requirement.
        requirement: Requirement,
        /// All non-excluded candidates for its package.
        available: Vec<S>,
        /// Source of the requirement.
        required_by: RequiredBy<S>,
    },
    /// Every candidate for one requested version set is excluded.
    AllCandidatesExcluded {
        /// Excluded package name.
        name: N,
        /// Requirement containing the failed version set.
        requirement: Requirement,
        /// Failed alternative within `requirement`.
        version_set: VersionSetId,
        /// Reasons attached to matching excluded candidates.
        reasons: Vec<StringId>,
        /// Source of the requirement.
        required_by: RequiredBy<S>,
    },
    /// Incompatible solvables of one package are required together.
    IncompatibleRequests {
        /// Shared package name.
        name: N,
        /// Incompatible solvables.
        solvables: Vec<S>,
    },
    /// A solvable's run constraint cannot be satisfied.
    Constrained {
        /// Version set prohibited by the constraint.
        constraint: VersionSetId,
        /// Solvable that imposed the constraint.
        constrained_by: S,
    },
    /// A locked solvable conflicts with another requirement.
    Locked {
        /// Locked solvable.
        locked: S,
    },
}

impl<N, S> ConflictHint<N, S> {
    /// Whether the hint maps directly to a top-level requirement of the request.
    fn is_top_level(&self) -> bool {
        matches!(
            self,
            ConflictHint::PackageUnavailable {
                required_by: RequiredBy::Problem,
                ..
            } | ConflictHint::NoMatchingVersion {
                required_by: RequiredBy::Problem,
                ..
            } | ConflictHint::AllCandidatesExcluded {
                required_by: RequiredBy::Problem,
                ..
            }
        )
    }
}

/// Represents a node that has been merged with others
///
/// Merging is done to simplify error messages, and happens when a group of
/// nodes satisfies the following criteria:
///
/// - They all have the same name
/// - They all have the same predecessor nodes
/// - They all have the same successor nodes
pub struct MergedConflictNode<S = SolvableId> {
    /// The list of solvable ids that have been merged into this node.
    pub ids: Vec<S>,
}

/// Graph representation of [`Conflict`]
///
/// The root of the graph is the "root solvable". Note that not all the
/// solvable's requirements are included in the graph, only those that are
/// directly or indirectly involved in the conflict.
#[derive(Clone)]
pub struct ConflictGraph<S = SolvableId> {
    /// The conflict graph as a directed petgraph.
    pub graph: DiGraph<ConflictNode<S>, ConflictEdge<S>>,
    /// The single source node for root constraints introduced to the solver.
    pub root_node: NodeIndex,
    /// A single sink node that consumes all unresolvable constraints.
    pub unresolved_node: Option<NodeIndex>,
}

impl<S: SolverId> ConflictGraph<S> {
    /// Writes a graphviz graph that represents this instance to the specified
    /// output.
    pub fn graphviz(
        &self,
        f: &mut impl std::io::Write,
        interner: &impl Interner<SolvableId = S>,
        simplify: bool,
    ) -> Result<(), std::io::Error> {
        let graph = &self.graph;

        let merged_nodes = if simplify {
            self.simplify(interner)
        } else {
            HashMap::default()
        };

        write!(f, "digraph {{")?;
        for nx in graph.node_indices() {
            let id = match graph.node_weight(nx).as_ref().unwrap() {
                ConflictNode::Root | ConflictNode::Solvable(_) => {
                    graph.node_weight(nx).unwrap().solvable_or_root()
                }
                _ => continue,
            };

            // If this is a merged node, skip it unless it is the first one in the group
            if let Some(solvable_id) = id.solvable() {
                if let Some(merged) = merged_nodes.get(&solvable_id) {
                    if solvable_id != merged.ids[0] {
                        continue;
                    }
                }
            }

            let mut added_edges = Vec::new();
            for edge in graph.edges_directed(nx, Direction::Outgoing) {
                let target = *graph.node_weight(edge.target()).unwrap();

                let color = match edge.weight() {
                    ConflictEdge::Requires(_) if target != ConflictNode::UnresolvedDependency => {
                        "black"
                    }
                    _ => "red",
                };

                let label = match edge.weight() {
                    ConflictEdge::Requires(requirement) => {
                        requirement.display(interner).to_string()
                    }
                    ConflictEdge::Conflict(ConflictCause::Constrains(version_set_id)) => {
                        interner.display_version_set(*version_set_id).to_string()
                    }
                    ConflictEdge::Conflict(ConflictCause::ForbidMultipleInstances)
                    | ConflictEdge::Conflict(ConflictCause::Locked(_)) => {
                        "already installed".to_string()
                    }
                    ConflictEdge::Conflict(ConflictCause::Excluded) => "excluded".to_string(),
                };

                let target = match target {
                    ConflictNode::Root | ConflictNode::Solvable(_) => {
                        let mut solvable_2 = target.solvable_or_root();
                        // If the target node has been merged, replace it by the first id in the
                        // group
                        if let Some(solvable_id) = solvable_2.solvable() {
                            if let Some(merged) = merged_nodes.get(&solvable_id) {
                                solvable_2 = merged.ids[0].into();

                                // Skip the edge if we would be adding a duplicate
                                if added_edges.contains(&solvable_2) {
                                    continue;
                                }
                                added_edges.push(solvable_2);
                            }
                        }

                        solvable_2.display(interner).to_string()
                    }
                    ConflictNode::UnresolvedDependency => "unresolved".to_string(),
                    ConflictNode::Excluded(reason) => {
                        format!("reason: {}", interner.display_string(reason))
                    }
                };

                write!(
                    f,
                    "\"{}\" -> \"{}\"[color={color}, label=\"{label}\"];",
                    id.display(interner),
                    target
                )?;
            }
        }
        write!(f, "}}")
    }

    /// Simplifies and collapses nodes so that these can be considered the same
    /// candidate
    pub fn simplify(
        &self,
        interner: &impl Interner<SolvableId = S>,
    ) -> HashMap<S, Rc<MergedConflictNode<S>>> {
        let graph = &self.graph;

        // Candidates only merge when their edges carry the same requirement or
        // the same `constrains` version set, so a merged line never reports a
        // constraint that only some of its candidates have.
        let merge_key = |edge: &ConflictEdge<S>| {
            let constrains = match edge {
                ConflictEdge::Conflict(ConflictCause::Constrains(version_set_id)) => {
                    Some(*version_set_id)
                }
                _ => None,
            };
            (edge.try_requires(), constrains)
        };

        // Gather information about nodes that can be merged
        let mut maybe_merge = HashMap::default();
        for node_id in graph.node_indices() {
            let candidate = match graph[node_id] {
                ConflictNode::Solvable(solvable_id) => solvable_id,
                ConflictNode::Root
                | ConflictNode::UnresolvedDependency
                | ConflictNode::Excluded(_) => continue,
            };

            // Candidates that require different version sets stay separate so each
            // distinct requirement is reported to the user (conda/rattler#2476).
            let predecessors: Vec<_> = graph
                .edges_directed(node_id, Direction::Incoming)
                .map(|e| (merge_key(e.weight()), e.source()))
                .sorted_unstable()
                .collect();
            let successors: Vec<_> = graph
                .edges(node_id)
                .map(|e| (merge_key(e.weight()), e.target()))
                .sorted_unstable()
                .collect();

            let name = interner
                .display_name(interner.solvable_name(candidate))
                .to_string();

            let entry = maybe_merge
                .entry((name, predecessors, successors))
                .or_insert(Vec::new());

            entry.push((node_id, candidate));
        }

        // Groups that display the same and fail only because requirements on
        // the same packages have no candidates, such as builds of one version
        // that each pin a different build of a missing package, say nothing
        // more on separate lines, so they merge too. Their requirements are
        // reported together (see `DisplayUnsat::merged_missing_requirements`).
        let mut groups = Vec::new();
        let mut missing_groups: HashMap<_, Vec<_>> = HashMap::default();
        for ((name, predecessors, _), group) in maybe_merge {
            match self.missing_package_names(interner, &group) {
                Some(missing_names) => {
                    let ids: Vec<S> = group.iter().map(|&(_, candidate)| candidate).collect();
                    let displayed = DisplayedAs::of(interner, &ids);
                    missing_groups
                        .entry((name, predecessors, missing_names, displayed))
                        .or_default()
                        .extend(group);
                }
                None => groups.push(group),
            }
        }
        groups.extend(missing_groups.into_values());

        let mut merged_candidates = HashMap::default();
        for m in groups {
            if m.len() > 1 {
                let m = Rc::new(MergedConflictNode {
                    ids: m.into_iter().map(|(_, snd)| snd).collect(),
                });
                for &id in &m.ids {
                    merged_candidates.insert(id, m.clone());
                }
            }
        }

        merged_candidates
    }

    /// When the only problem of every candidate in `group` is requirements
    /// that have no candidates, the sorted names of the packages those
    /// requirements are on.
    fn missing_package_names(
        &self,
        interner: &impl Interner<SolvableId = S>,
        group: &[(NodeIndex, S)],
    ) -> Option<Vec<String>> {
        let unresolved_node = self.unresolved_node?;
        let mut names = Vec::new();
        for &(node, _) in group {
            let mut edges = self.graph.edges(node).peekable();
            edges.peek()?;
            for edge in edges {
                let requirement = edge.weight().try_requires()?;
                if edge.target() != unresolved_node {
                    return None;
                }
                names.extend(requirement.version_sets(interner).map(|version_set| {
                    interner
                        .display_name(interner.version_set_name(version_set))
                        .to_string()
                }));
            }
        }
        names.sort();
        names.dedup();
        Some(names)
    }

    fn get_installable_set(&self) -> HashSet<NodeIndex> {
        let mut installable = HashSet::new();

        // Definition: a package is installable if it does not have any outgoing
        // conflicting edges and if each of its dependencies has at least one
        // installable option.

        // Algorithm: propagate installability bottom-up
        let mut dfs = DfsPostOrder::new(&self.graph, self.root_node);
        'outer_loop: while let Some(nx) = dfs.next(&self.graph) {
            if self.unresolved_node == Some(nx) {
                // The unresolved node isn't installable
                continue;
            }

            // Determine any incoming "exclude" edges to the node. This would indicate that
            // the node is disabled for external reasons.
            let excluding_edges = self
                .graph
                .edges_directed(nx, Direction::Incoming)
                .any(|e| matches!(e.weight(), ConflictEdge::Conflict(ConflictCause::Excluded)));
            if excluding_edges {
                // Nodes with incoming disabling edges aren't installable
                continue;
            }

            let outgoing_conflicts = self
                .graph
                .edges_directed(nx, Direction::Outgoing)
                .any(|e| matches!(e.weight(), ConflictEdge::Conflict(_)));
            if outgoing_conflicts {
                // Nodes with outgoing conflicts aren't installable
                continue;
            }

            // Edges grouped by dependency
            let dependencies = self
                .graph
                .edges_directed(nx, Direction::Outgoing)
                .map(|e| match e.weight() {
                    ConflictEdge::Requires(version_set_id) => (version_set_id, e.target()),
                    ConflictEdge::Conflict(_) => unreachable!(),
                })
                .chunk_by(|(version_set_id, _)| *version_set_id);

            for (_, mut deps) in &dependencies {
                if deps.all(|(_, target)| !installable.contains(&target)) {
                    // No installable options for this dep
                    continue 'outer_loop;
                }
            }

            // The package is installable!
            installable.insert(nx);
        }

        installable
    }

    fn get_missing_set(&self) -> HashSet<NodeIndex> {
        // Definition: a package is missing if it is not involved in any conflicts, yet
        // it is not installable

        let mut missing = HashSet::new();
        match self.unresolved_node {
            None => return missing,
            Some(nx) => missing.insert(nx),
        };

        // Algorithm: propagate missing bottom-up
        let mut dfs = DfsPostOrder::new(&self.graph, self.root_node);
        while let Some(nx) = dfs.next(&self.graph) {
            let outgoing_conflicts = self
                .graph
                .edges_directed(nx, Direction::Outgoing)
                .any(|e| matches!(e.weight(), ConflictEdge::Conflict(_)));
            if outgoing_conflicts {
                // Nodes with outgoing conflicts aren't missing
                continue;
            }

            // Edges grouped by dependency
            let dependencies = self
                .graph
                .edges_directed(nx, Direction::Outgoing)
                .map(|e| match e.weight() {
                    ConflictEdge::Requires(version_set_id) => (version_set_id, e.target()),
                    ConflictEdge::Conflict(_) => unreachable!(),
                })
                .chunk_by(|(version_set_id, _)| *version_set_id);

            // Missing if at least one dependency is missing
            if dependencies
                .into_iter()
                .any(|(_, mut deps)| deps.all(|(_, target)| missing.contains(&target)))
            {
                missing.insert(nx);
            }
        }

        missing
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
enum ChildOrder {
    HasRemainingSiblings,
    Last,
}

struct Indenter {
    levels: Vec<ChildOrder>,
    top_level_indent: bool,
}

impl Indenter {
    fn new(top_level_indent: bool) -> Self {
        Self {
            levels: Vec::new(),
            top_level_indent,
        }
    }

    fn is_at_top_level(&self) -> bool {
        self.levels.len() == 1
    }

    fn push_level(&self) -> Self {
        self.push_level_with_order(ChildOrder::HasRemainingSiblings)
    }

    fn push_level_with_order(&self, order: ChildOrder) -> Self {
        let mut levels = self.levels.clone();
        levels.push(order);
        Self {
            levels,
            top_level_indent: self.top_level_indent,
        }
    }

    fn set_last(&mut self) {
        *self.levels.last_mut().unwrap() = ChildOrder::Last;
    }

    fn get_indent(&self) -> String {
        assert!(!self.levels.is_empty());

        let mut s = String::new();

        let deepest_level = self.levels.len() - 1;

        for (level, &order) in self.levels.iter().enumerate() {
            if level == 0 && !self.top_level_indent {
                // Skip
                continue;
            }

            let is_at_deepest_level = level == deepest_level;

            let tree_prefix = match (is_at_deepest_level, order) {
                (true, ChildOrder::HasRemainingSiblings) => "├─",
                (true, ChildOrder::Last) => "└─",
                (false, ChildOrder::HasRemainingSiblings) => "│ ",
                (false, ChildOrder::Last) => "  ",
            };

            // TODO: are these the right characters? Alternatives: https://en.wikipedia.org/wiki/Box-drawing_character or look at mamba

            s.push_str(tree_prefix);
            s.push(' ');
        }

        s
    }
}

/// The candidates the report prints on one line: a group that
/// [`ConflictGraph::simplify`] merged, or a single candidate.
struct CandidateGroup<S> {
    key: CandidateGroupKey<S>,
    ids: Vec<S>,
}

/// Identifies a [`CandidateGroup`]: every candidate of a group has the same
/// key, and no two groups share one.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct CandidateGroupKey<S>(S);

impl<S: SolverId> CandidateGroup<S> {
    /// The group that `solvable_id` is printed in.
    fn of(solvable_id: S, merged_candidates: &HashMap<S, Rc<MergedConflictNode<S>>>) -> Self {
        match merged_candidates.get(&solvable_id) {
            Some(merged) => Self {
                key: CandidateGroupKey(merged.ids.first().copied().unwrap_or(solvable_id)),
                ids: merged.ids.clone(),
            },
            None => Self {
                key: CandidateGroupKey(solvable_id),
                ids: vec![solvable_id],
            },
        }
    }
}

/// The text [`Interner::display_merged_solvables`] shows for some candidates.
/// Candidates with the same text look the same to the reader.
#[derive(PartialEq, Eq, Hash)]
struct DisplayedAs(String);

impl DisplayedAs {
    fn of<I: Interner>(interner: &I, solvables: &[I::SolvableId]) -> Self {
        Self(interner.display_merged_solvables(solvables).to_string())
    }
}

/// A struct implementing [`fmt::Display`] that generates a user-friendly
/// representation of a conflict graph
pub struct DisplayUnsat<'i, I: Interner> {
    graph: ConflictGraph<I::SolvableId>,
    merged_candidates: HashMap<I::SolvableId, Rc<MergedConflictNode<I::SolvableId>>>,
    installable_set: HashSet<NodeIndex>,
    missing_set: HashSet<NodeIndex>,
    /// Solvables whose group displays the same as another group of the
    /// conflict, so their lines need the detailed display.
    ambiguous: HashSet<I::SolvableId>,
    /// The root requirements every solution must satisfy, which can rule out
    /// all candidates of a requirement on the same package.
    unconditional_root_requirements: Vec<VersionSetId>,
    /// The graph node of each solvable in the conflict.
    node_of: HashMap<I::SolvableId, NodeIndex>,
    interner: &'i I,
}

impl<'i, I: Interner> DisplayUnsat<'i, I> {
    pub(crate) fn new(
        graph: ConflictGraph<I::SolvableId>,
        interner: &'i I,
        unconditional_root_requirements: Vec<VersionSetId>,
    ) -> Self {
        let merged_candidates = graph.simplify(interner);
        let installable_set = graph.get_installable_set();
        let missing_set = graph.get_missing_set();

        // Candidates that display the same as another candidate of the
        // conflict need the detailed display. That is the case for groups
        // with the same text, and for a line that conflicts with a version it
        // seems to contain, such as `a 2 | 3, which conflicts with a 3` when
        // the two `a 3` are different candidates.
        let group_of = |solvable_id| CandidateGroup::of(solvable_id, &merged_candidates);
        let mut groups_by_text: HashMap<DisplayedAs, Vec<CandidateGroup<I::SolvableId>>> =
            HashMap::default();
        let mut seen = HashSet::new();
        for nx in graph.graph.node_indices() {
            let Some(solvable_id) = graph.graph[nx].solvable() else {
                continue;
            };
            let group = group_of(solvable_id);
            if !seen.insert(group.key) {
                continue;
            }
            groups_by_text
                .entry(DisplayedAs::of(interner, &group.ids))
                .or_default()
                .push(group);
        }
        let mut ambiguous: HashSet<_> = groups_by_text
            .into_values()
            .filter(|groups| groups.len() > 1)
            .flatten()
            .flat_map(|group| group.ids)
            .collect();
        // How each candidate of a group displays on its own.
        let mut candidate_texts: HashMap<CandidateGroupKey<I::SolvableId>, HashSet<DisplayedAs>> =
            HashMap::default();
        for e in graph.graph.edge_references() {
            if e.weight() != &ConflictEdge::Conflict(ConflictCause::ForbidMultipleInstances) {
                continue;
            }
            let (Some(source), Some(target)) = (
                graph.graph[e.source()].solvable(),
                graph.graph[e.target()].solvable(),
            ) else {
                continue;
            };
            let (source_group, target_group) = (group_of(source), group_of(target));
            for group in [&source_group, &target_group] {
                candidate_texts.entry(group.key).or_insert_with(|| {
                    group
                        .ids
                        .iter()
                        .map(|&s| DisplayedAs::of(interner, &[s]))
                        .collect()
                });
            }
            if !candidate_texts[&source_group.key].is_disjoint(&candidate_texts[&target_group.key])
            {
                ambiguous.extend(source_group.ids);
                ambiguous.extend(target_group.ids);
            }
        }

        let node_of = graph
            .graph
            .node_indices()
            .filter_map(|nx| {
                graph.graph[nx]
                    .solvable()
                    .map(|solvable_id| (solvable_id, nx))
            })
            .collect();

        Self {
            graph,
            merged_candidates,
            installable_set,
            missing_set,
            ambiguous,
            unconditional_root_requirements,
            node_of,
            interner,
        }
    }

    /// Writes the line for requirements that have no candidates. Several
    /// requirements come from merged candidates that each require one of
    /// them; all are on the same packages, so the first one stands for the
    /// rest.
    fn fmt_missing(
        &self,
        f: &mut Formatter<'_>,
        indent: &str,
        top_level: bool,
        requirements: &[Requirement],
    ) -> fmt::Result {
        let Some(&first) = requirements.first() else {
            return Ok(());
        };
        let mut req = first.display(self.interner).to_string();
        if requirements.len() > 1 {
            let names = first
                .version_sets(self.interner)
                .map(|version_set| {
                    self.interner
                        .display_name(self.interner.version_set_name(version_set))
                        .to_string()
                })
                .unique()
                .join(" or ");
            req = format!(
                "{req} or {} other {names} requirements",
                requirements.len() - 1
            );
        }
        // A requested requirement on the same package rules out any candidate
        // outside of it, so name it as the one to change.
        let compatible = self
            .requested_alongside(first)
            .map(|requested| format!(" that are compatible with the requested {requested}"))
            .unwrap_or_default();
        if top_level {
            writeln!(f, "{indent}No candidates were found for {req}{compatible}.")
        } else {
            writeln!(
                f,
                "{indent}{req}, for which no candidates were found{compatible}."
            )
        }
    }

    /// For a group merged from candidates that each fail only because a
    /// different requirement has no candidates, those requirements grouped by
    /// the packages they are on, each group sorted by how it displays. `None`
    /// when the candidates of the group share their requirements, which are
    /// then reported as usual.
    fn merged_missing_requirements(
        &self,
        group: &[I::SolvableId],
    ) -> Option<Vec<Vec<Requirement>>> {
        let unresolved_node = self.graph.unresolved_node?;
        let mut per_candidate = Vec::new();
        for solvable_id in group {
            let mut requirements = Vec::new();
            for edge in self.graph.graph.edges(*self.node_of.get(solvable_id)?) {
                let requirement = edge.weight().try_requires()?;
                if edge.target() != unresolved_node {
                    return None;
                }
                requirements.push(requirement);
            }
            requirements.sort_unstable();
            per_candidate.push(requirements);
        }
        if per_candidate.iter().all_equal() {
            return None;
        }

        let mut by_names: Vec<(Vec<String>, Vec<Requirement>)> = Vec::new();
        for requirement in per_candidate.into_iter().flatten().unique() {
            let names: Vec<String> = requirement
                .version_sets(self.interner)
                .map(|version_set| {
                    self.interner
                        .display_name(self.interner.version_set_name(version_set))
                        .to_string()
                })
                .sorted()
                .dedup()
                .collect();
            match by_names.iter_mut().find(|(existing, _)| *existing == names) {
                Some((_, requirements)) => requirements.push(requirement),
                None => by_names.push((names, vec![requirement])),
            }
        }
        Some(
            by_names
                .into_iter()
                .sorted_by(|(a, _), (b, _)| a.cmp(b))
                .map(|(_, requirements)| {
                    requirements
                        .into_iter()
                        .sorted_by_cached_key(|requirement| {
                            requirement.display(self.interner).to_string()
                        })
                        .collect()
                })
                .collect(),
        )
    }

    /// The unconditional root requirements, other than `requirement`, on a
    /// package that `requirement` is on, displayed and joined with "and".
    /// Providers often load only the records that match those requirements,
    /// so they are what to change when `requirement` has no candidates.
    fn requested_alongside(&self, requirement: Requirement) -> Option<String> {
        let own: Vec<VersionSetId> = requirement.version_sets(self.interner).collect();
        let names: HashSet<I::NameId> = own
            .iter()
            .map(|&version_set| self.interner.version_set_name(version_set))
            .collect();
        let requested: Vec<String> = self
            .unconditional_root_requirements
            .iter()
            .filter(|version_set| {
                !own.contains(version_set)
                    && names.contains(&self.interner.version_set_name(**version_set))
            })
            .map(|&version_set| {
                Requirement::Single(version_set)
                    .display(self.interner)
                    .to_string()
            })
            .collect();
        (!requested.is_empty()).then(|| requested.join(" and "))
    }

    /// The group that `solvable_id` is printed in.
    fn group_of(&self, solvable_id: I::SolvableId) -> CandidateGroup<I::SolvableId> {
        CandidateGroup::of(solvable_id, &self.merged_candidates)
    }

    /// The candidates to list under a requirement: one per
    /// [`CandidateGroup`], leaving out the ones already printed in the tree.
    /// Filtering before the last child is marked keeps every branch closed.
    fn unreported_candidates(
        &self,
        candidates: impl IntoIterator<Item = NodeIndex>,
        reported: &HashSet<SolvableIdOrRoot<I::SolvableId>>,
    ) -> Vec<NodeIndex> {
        let mut seen = HashSet::new();
        candidates
            .into_iter()
            .filter(|&nx| {
                self.graph.graph[nx].solvable().is_some_and(|solvable_id| {
                    !reported.contains(&SolvableIdOrRoot::from(solvable_id))
                        && seen.insert(self.group_of(solvable_id).key)
                })
            })
            .collect()
    }

    /// Displays the solvables, with detail when one of them would otherwise
    /// look the same as another candidate in the report.
    fn display_solvables(&self, solvables: &[I::SolvableId]) -> String {
        if solvables.iter().any(|s| self.ambiguous.contains(s)) {
            self.interner
                .display_merged_solvables_detailed(solvables)
                .to_string()
        } else {
            self.interner
                .display_merged_solvables(solvables)
                .to_string()
        }
    }

    /// Returns the reason a solvable was excluded, if it was.
    fn excluded_reason(&self, solvable_id: I::SolvableId) -> Option<StringId> {
        let graph = &self.graph.graph;
        let node = graph
            .node_indices()
            .find(|&node| graph[node] == ConflictNode::Solvable(solvable_id))?;
        graph.edges(node).find_map(|e| match e.weight() {
            ConflictEdge::Conflict(ConflictCause::Excluded) => match graph[e.target()] {
                ConflictNode::Excluded(reason) => Some(reason),
                _ => unreachable!("an excluded edge must point to an excluded node"),
            },
            _ => None,
        })
    }

    /// Names of the packages whose versions the conflict is about: the
    /// packages of which two versions would be needed, and the packages whose
    /// candidates are ruled out by a `constrains`. Locks are reported on their
    /// own line, so they are left out here.
    fn conflicting_names(&self) -> Vec<String> {
        let graph = &self.graph.graph;
        let mut names = graph
            .edge_references()
            .flat_map(|e| match e.weight() {
                ConflictEdge::Conflict(ConflictCause::ForbidMultipleInstances) => {
                    vec![graph[e.source()].solvable(), graph[e.target()].solvable()]
                }
                ConflictEdge::Conflict(ConflictCause::Constrains(_)) => {
                    vec![graph[e.target()].solvable()]
                }
                _ => Vec::new(),
            })
            .flatten()
            .map(|s| {
                self.interner
                    .display_name(self.interner.solvable_name(s))
                    .to_string()
            })
            .collect::<Vec<_>>();
        names.sort();
        names.dedup();
        names
    }

    /// Writes which of the requested packages conflict with each other, the
    /// conclusion PubGrub ends with: the tree shows how, this names the
    /// requirements the user can change. A requested requirement that cannot
    /// be installed is listed with a smallest set of other requested
    /// requirements that, by the clauses in the conflict graph, leave none of
    /// its candidates installable. Requirements that cannot be installed
    /// whatever else is requested, such as ones ruled out by a lock, are left
    /// out.
    fn fmt_requested_conflicts(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let graph = &self.graph.graph;
        let requested: Vec<Requirement> = graph
            .edges(self.graph.root_node)
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .filter_map(|e| e.weight().try_requires())
            .unique()
            .collect();
        let implications = Implications::new(&self.graph, self.interner);

        let mut conflicts: Vec<RequestedConflict> = Vec::new();
        for &blamed in &requested {
            let Some(options) = implications.options.get(&blamed) else {
                continue;
            };
            if options
                .iter()
                .any(|candidate| self.installable_set.contains(&candidate.0))
            {
                continue;
            }
            let ruled_out = |specs: &[Requirement]| {
                implications
                    .ruled_out_given(specs)
                    .is_some_and(|ruled_out| {
                        options
                            .iter()
                            .all(|candidate| ruled_out.contains(candidate))
                    })
            };
            let mut others: Vec<_> = requested.iter().copied().filter(|&r| r != blamed).collect();
            if ruled_out(&[]) || !ruled_out(&others) {
                continue;
            }
            // Drop every requirement that is not needed to rule out the
            // blamed one, so each one that is listed matters.
            let mut index = 0;
            while index < others.len() {
                let mut without = others.clone();
                without.remove(index);
                if ruled_out(&without) {
                    others = without;
                } else {
                    index += 1;
                }
            }
            let conflict = RequestedConflict {
                blamed,
                ruled_out_by: others,
            };
            // Two requirements that rule each other out are reported once.
            if conflicts
                .iter()
                .any(|reported| reported.involved() == conflict.involved())
            {
                continue;
            }
            conflicts.push(conflict);
        }
        if conflicts.is_empty() {
            return Ok(());
        }

        writeln!(f, "The conflict comes from these requested packages:")?;
        let indenter = Indenter::new(true);
        let mut lines = conflicts.into_iter().peekable();
        while let Some(RequestedConflict {
            blamed,
            ruled_out_by,
        }) = lines.next()
        {
            let others = ruled_out_by
                .iter()
                .map(|r| r.display(self.interner).to_string())
                .collect::<Vec<_>>();
            let others = match others.as_slice() {
                [rest @ .., last] if !rest.is_empty() => {
                    format!("{} and {last}", rest.join(", "))
                }
                _ => others.join(""),
            };
            let indenter = indenter.push_level_with_order(match lines.peek() {
                Some(_) => ChildOrder::HasRemainingSiblings,
                None => ChildOrder::Last,
            });
            writeln!(
                f,
                "{}{} conflicts with {others}",
                indenter.get_indent(),
                blamed.display(self.interner)
            )?;
        }
        Ok(())
    }

    fn fmt_graph(
        &self,
        f: &mut Formatter<'_>,
        top_level_edges: &[EdgeReference<'_, ConflictEdge<I::SolvableId>>],
        top_level_indent: bool,
    ) -> fmt::Result {
        pub enum DisplayOp {
            Requirement(Requirement, Vec<EdgeIndex>),
            /// Requirements on the same packages that have no candidates,
            /// one from each of the merged candidates that require them.
            MissingRequirements(Vec<Requirement>),
            Candidate(NodeIndex),
            /// A `constrains` of the candidate node on the version set.
            Constraint(NodeIndex, VersionSetId, ConstraintLine),
        }

        /// Whether a candidate's `constrains` lines follow its requirements,
        /// which decides how they read.
        #[derive(Clone, Copy)]
        pub enum ConstraintLine {
            /// Under "would require", as "and constrain …".
            AfterRequirements,
            /// Under "would constrain".
            OnlyConstraints,
        }

        let graph = &self.graph.graph;
        let installable_nodes = &self.installable_set;
        let mut reported = HashSet::new();

        // Note: we are only interested in requires edges here
        let indenter = Indenter::new(top_level_indent);
        let mut stack = top_level_edges
            .iter()
            .filter(|e| e.weight().try_requires().is_some())
            .chunk_by(|e| e.weight().requires())
            .into_iter()
            .map(|(version_set_id, group)| {
                let edges: Vec<_> = group.map(|e| e.id()).collect();
                (version_set_id, edges)
            })
            .sorted_by_key(|(_version_set_id, edges)| {
                edges
                    .iter()
                    .any(|&edge| installable_nodes.contains(&graph.edge_endpoints(edge).unwrap().1))
            })
            .map(|(version_set_id, edges)| {
                (
                    DisplayOp::Requirement(version_set_id, edges),
                    indenter.push_level(),
                )
            })
            .collect::<Vec<_>>();

        if !stack.is_empty() {
            // Mark the first element of the stack as not having any remaining siblings
            stack[0].1.set_last();
        }

        while let Some((node, indenter)) = stack.pop() {
            let top_level = indenter.is_at_top_level();
            let indent = indenter.get_indent();

            match node {
                DisplayOp::Requirement(requirement, edges) => {
                    debug_assert!(!edges.is_empty());

                    let installable = edges.iter().any(|&e| {
                        let (_, target) = graph.edge_endpoints(e).unwrap();
                        installable_nodes.contains(&target)
                    });

                    let req = requirement.display(self.interner).to_string();

                    let target_nx = graph.edge_endpoints(edges[0]).unwrap().1;
                    let missing =
                        edges.len() == 1 && graph[target_nx] == ConflictNode::UnresolvedDependency;
                    // An option of an installable requirement whose only
                    // problem is that another version of the same package is
                    // installed adds nothing next to that version, so it is
                    // not listed.
                    let only_forbids_multiple = |nx: NodeIndex| {
                        let mut out = graph.edges(nx).peekable();
                        out.peek().is_some()
                            && out.all(|e| {
                                e.weight()
                                    == &ConflictEdge::Conflict(
                                        ConflictCause::ForbidMultipleInstances,
                                    )
                            })
                    };
                    let is_listed = |nx: &NodeIndex| {
                        !installable
                            || installable_nodes.contains(nx)
                            || !only_forbids_multiple(*nx)
                    };
                    // When every candidate that would be listed was already
                    // explained earlier in the tree, refer back to it instead
                    // of printing an empty or repeated subtree.
                    let mut listed = edges
                        .iter()
                        .map(|&e| graph.edge_endpoints(e).unwrap().1)
                        .filter(is_listed)
                        .peekable();
                    let explained_above = listed.peek().is_some()
                        && listed.all(|nx| {
                            graph[nx]
                                .solvable()
                                .is_some_and(|s| reported.contains(&SolvableIdOrRoot::from(s)))
                        });
                    if !missing && explained_above {
                        let state = if installable { "can" } else { "cannot" };
                        if top_level {
                            writeln!(f, "{indent}{req} {state} be installed (as reported above)")?;
                        } else {
                            writeln!(
                                f,
                                "{indent}{req}, which {state} be installed (as reported above)"
                            )?;
                        }
                    } else if missing {
                        self.fmt_missing(f, &indent, top_level, &[requirement])?;
                    } else if installable {
                        // Package can be installed (only mentioned for top-level requirements)
                        if top_level {
                            writeln!(
                                f,
                                "{indent}{req} can be installed with any of the following options:"
                            )?;
                        } else {
                            writeln!(
                                f,
                                "{indent}{req}, which can be installed with any of the following options:"
                            )?;
                        }

                        // List every option, not only the installable ones:
                        // why the other options fail is often what the user
                        // has to change (see prefix-dev/resolvo#252). The
                        // stack prints the last child first, so installable
                        // options are sorted to the end to be shown first.
                        let candidates = edges
                            .iter()
                            .filter(|&&e| is_listed(&graph.edge_endpoints(e).unwrap().1))
                            .sorted_by_key(|&&e| {
                                installable_nodes.contains(&graph.edge_endpoints(e).unwrap().1)
                            })
                            .map(|&e| graph.edge_endpoints(e).unwrap().1);
                        let mut children: Vec<_> = self
                            .unreported_candidates(candidates, &reported)
                            .into_iter()
                            .map(|nx| (DisplayOp::Candidate(nx), indenter.push_level()))
                            .collect();
                        if let Some((_, first)) = children.first_mut() {
                            first.set_last();
                        }
                        stack.extend(children);
                    } else {
                        // Package cannot be installed (the conflicting requirement is further down
                        // the tree)
                        if top_level {
                            writeln!(
                                f,
                                "{indent}{req} cannot be installed because there are no viable options:"
                            )?;
                        } else {
                            writeln!(
                                f,
                                "{indent}{req}, which cannot be installed because there are no viable options:"
                            )?;
                        }

                        let candidates = edges.iter().map(|&e| graph.edge_endpoints(e).unwrap().1);
                        let mut children: Vec<_> = self
                            .unreported_candidates(candidates, &reported)
                            .into_iter()
                            .map(|nx| (DisplayOp::Candidate(nx), indenter.push_level()))
                            .collect();
                        if let Some((_, first)) = children.first_mut() {
                            first.set_last();
                        }
                        stack.extend(children);
                    }
                }
                DisplayOp::MissingRequirements(requirements) => {
                    self.fmt_missing(f, &indent, top_level, &requirements)?;
                }
                DisplayOp::Constraint(candidate, version_set_id, line) => {
                    let name = self
                        .interner
                        .display_name(self.interner.version_set_name(version_set_id));
                    let version_set = self.interner.display_version_set(version_set_id);
                    let prefix = match line {
                        ConstraintLine::AfterRequirements => "and constrain ",
                        ConstraintLine::OnlyConstraints => "",
                    };
                    // The candidates this constraint rules out.
                    let excluded: Vec<_> = graph
                        .edges(candidate)
                        .filter(|e| {
                            e.weight()
                                == &ConflictEdge::Conflict(ConflictCause::Constrains(
                                    version_set_id,
                                ))
                        })
                        .filter_map(|e| graph[e.target()].solvable())
                        .collect();
                    if excluded.is_empty() {
                        writeln!(
                            f,
                            "{indent}{prefix}{name} {version_set}, which conflicts with any installable versions previously reported",
                        )?;
                    } else {
                        writeln!(
                            f,
                            "{indent}{prefix}{name} {version_set}, which conflicts with {}{}",
                            self.display_solvables(&excluded),
                            reported_above(&excluded, &reported)
                        )?;
                    }
                }
                DisplayOp::Candidate(candidate) => {
                    let solvable_id = graph[candidate].solvable_or_root();
                    let group = solvable_id.solvable().map(|s| self.group_of(s));

                    // A sibling's subtree printed this candidate after the
                    // siblings were laid out. Refer back to it rather than
                    // skipping the line, which would leave the branch open.
                    if !reported.insert(solvable_id) {
                        if let Some(group) = &group {
                            writeln!(
                                f,
                                "{indent}{} (as reported above)",
                                self.display_solvables(&group.ids)
                            )?;
                        }
                        continue;
                    }

                    let version = match &group {
                        Some(group) => {
                            reported.extend(group.ids.iter().copied().map(SolvableIdOrRoot::from));
                            self.display_solvables(&group.ids)
                        }
                        None => "<root>".to_string(),
                    };

                    let excluded = graph
                        .edges_directed(candidate, Direction::Outgoing)
                        .find_map(|e| match e.weight() {
                            ConflictEdge::Conflict(ConflictCause::Excluded) => {
                                let ConflictNode::Excluded(reason) = graph[e.target()] else {
                                    unreachable!();
                                };
                                Some(reason)
                            }
                            _ => None,
                        });
                    // The versions of the same package this candidate cannot
                    // be installed next to.
                    let conflicting_versions: Vec<_> = graph
                        .edges(candidate)
                        .filter(|e| {
                            e.weight()
                                == &ConflictEdge::Conflict(ConflictCause::ForbidMultipleInstances)
                        })
                        .filter_map(|e| graph[e.target()].solvable())
                        .collect();
                    let is_leaf = graph.edges(candidate).next().is_none();

                    if let Some(excluded_reason) = excluded {
                        writeln!(
                            f,
                            "{indent}{version} is excluded because {reason}",
                            reason = self.interner.display_string(excluded_reason),
                        )?;
                    } else if is_leaf {
                        writeln!(f, "{indent}{version}")?;
                    } else if !conflicting_versions.is_empty() {
                        writeln!(
                            f,
                            "{indent}{version}, which conflicts with {}{}.",
                            self.display_solvables(&conflicting_versions),
                            reported_above(&conflicting_versions, &reported)
                        )?;
                    } else {
                        // A candidate can both require packages and constrain
                        // others; show both so a constraint is never reported
                        // without the requirement that brought its target in.
                        let has_requires = graph
                            .edges(candidate)
                            .any(|e| e.weight().try_requires().is_some());
                        let constraint_line = if has_requires {
                            ConstraintLine::AfterRequirements
                        } else {
                            ConstraintLine::OnlyConstraints
                        };
                        let constraints = graph
                            .edges(candidate)
                            .filter_map(|e| match e.weight() {
                                ConflictEdge::Conflict(ConflictCause::Constrains(
                                    version_set_id,
                                )) => Some(*version_set_id),
                                _ => None,
                            })
                            .unique()
                            .map(|version_set_id| {
                                (
                                    DisplayOp::Constraint(
                                        candidate,
                                        version_set_id,
                                        constraint_line,
                                    ),
                                    indenter.push_level(),
                                )
                            });
                        let merged_missing = group
                            .as_ref()
                            .and_then(|group| self.merged_missing_requirements(&group.ids));
                        let requirements: Vec<_> = match merged_missing {
                            Some(missing) => missing
                                .into_iter()
                                .map(|requirements| {
                                    (
                                        DisplayOp::MissingRequirements(requirements),
                                        indenter.push_level(),
                                    )
                                })
                                .collect(),
                            None => graph
                                .edges(candidate)
                                .filter_map(|e| e.weight().try_requires().map(|r| (r, e.id())))
                                .chunk_by(|(requirement, _)| *requirement)
                                .into_iter()
                                .map(|(requirement, group)| {
                                    let edges: Vec<_> = group.map(|(_, e)| e).collect();
                                    (requirement, edges)
                                })
                                .sorted_by_key(|(_requirement, edges)| {
                                    edges.iter().any(|&edge| {
                                        installable_nodes
                                            .contains(&graph.edge_endpoints(edge).unwrap().1)
                                    })
                                })
                                .map(|(requirement, edges)| {
                                    (
                                        DisplayOp::Requirement(requirement, edges),
                                        indenter.push_level(),
                                    )
                                })
                                .collect(),
                        };

                        match constraint_line {
                            ConstraintLine::AfterRequirements => {
                                writeln!(f, "{indent}{version} would require")?
                            }
                            ConstraintLine::OnlyConstraints => {
                                writeln!(f, "{indent}{version} would constrain")?
                            }
                        }

                        // The stack prints the last element first: constraints
                        // go first in the vector so they print after the
                        // requirements.
                        let mut children: Vec<_> = constraints.chain(requirements).collect();
                        if !children.is_empty() {
                            children[0].1.set_last();
                        }
                        stack.extend(children);
                    }
                }
            }
        }

        Ok(())
    }
}

/// " reported above" when every solvable was already printed in the tree, so
/// a back reference never points at a line that comes later.
fn reported_above<S: SolverId>(
    solvables: &[S],
    reported: &HashSet<SolvableIdOrRoot<S>>,
) -> &'static str {
    if solvables
        .iter()
        .all(|&s| reported.contains(&SolvableIdOrRoot::from(s)))
    {
        " reported above"
    } else {
        ""
    }
}

/// A requested requirement that cannot be installed, with a smallest set of
/// other requested requirements that rules out all of its candidates.
struct RequestedConflict {
    blamed: Requirement,
    ruled_out_by: Vec<Requirement>,
}

impl RequestedConflict {
    /// Every requirement the conflict involves, in a fixed order.
    fn involved(&self) -> Vec<Requirement> {
        let mut involved = self.ruled_out_by.clone();
        involved.push(self.blamed);
        involved.sort();
        involved
    }
}

/// A node of the conflict graph that is a solvable, as opposed to the root,
/// the node of a missing dependency, or an exclusion reason.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Candidate(NodeIndex);

impl Candidate {
    fn of<S: SolverId>(graph: &ConflictGraph<S>, nx: NodeIndex) -> Option<Self> {
        graph.graph[nx].solvable().map(|_| Self(nx))
    }
}

/// A requirement shared by alternative dependency paths: either the exact
/// same requirement, or a package required with possibly different ranges.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ImpliedRequirement<N> {
    Exact(Requirement),
    Package(N),
}

/// What the clauses of a conflict graph imply about which candidates cannot
/// be installed once some requested requirements are installed. Every
/// conclusion follows from the clauses, so the report never names a
/// requirement that does not take part in the conflict.
struct Implications<N> {
    /// The candidates of each requirement; empty for a missing dependency.
    options: HashMap<Requirement, Vec<Candidate>>,
    /// The package of a requirement whose alternatives all have the same name.
    requirement_names: HashMap<Requirement, N>,
    /// The requirements of each candidate.
    requires: HashMap<Candidate, Vec<Requirement>>,
    /// The candidates each candidate rules out with a `constrains`, one list
    /// per constrained version set.
    constrains: HashMap<Candidate, Vec<Vec<Candidate>>>,
    /// The name of each candidate of which only one version can be installed.
    single_instance_name: HashMap<Candidate, N>,
    /// Candidates that cannot be installed whatever is requested: excluded,
    /// locked out, or constrained by the root.
    always_ruled_out: HashSet<Candidate>,
    candidates: Vec<Candidate>,
}

impl<N: SolverId> Implications<N> {
    fn new<I: Interner<NameId = N>>(graph: &ConflictGraph<I::SolvableId>, interner: &I) -> Self {
        let mut options: HashMap<Requirement, Vec<Candidate>> = HashMap::default();
        let mut requires: HashMap<Candidate, Vec<Requirement>> = HashMap::default();
        let mut constrains: HashMap<Candidate, HashMap<VersionSetId, Vec<Candidate>>> =
            HashMap::default();
        let mut single_instance_names = HashSet::new();
        let mut always_ruled_out = HashSet::new();
        let candidate = |node| Candidate::of(graph, node);
        let name = |candidate: Candidate| {
            graph.graph[candidate.0]
                .solvable()
                .map(|s| interner.solvable_name(s))
        };
        for e in graph.graph.edge_references() {
            match *e.weight() {
                ConflictEdge::Requires(requirement) => {
                    // A requirement without candidates keeps an empty list.
                    let targets = options.entry(requirement).or_default();
                    if let Some(target) = candidate(e.target())
                        && !targets.contains(&target)
                    {
                        targets.push(target);
                    }
                    if let Some(source) = candidate(e.source()) {
                        let required = requires.entry(source).or_default();
                        if !required.contains(&requirement) {
                            required.push(requirement);
                        }
                    }
                }
                ConflictEdge::Conflict(ConflictCause::Constrains(version_set_id)) => {
                    let Some(target) = candidate(e.target()) else {
                        continue;
                    };
                    if e.source() == graph.root_node {
                        always_ruled_out.insert(target);
                    } else if let Some(source) = candidate(e.source()) {
                        constrains
                            .entry(source)
                            .or_default()
                            .entry(version_set_id)
                            .or_default()
                            .push(target);
                    }
                }
                ConflictEdge::Conflict(ConflictCause::ForbidMultipleInstances) => {
                    single_instance_names.extend(candidate(e.source()).and_then(name));
                    single_instance_names.extend(candidate(e.target()).and_then(name));
                }
                ConflictEdge::Conflict(ConflictCause::Locked(_)) => {
                    always_ruled_out.extend(candidate(e.target()));
                }
                ConflictEdge::Conflict(ConflictCause::Excluded) => {
                    always_ruled_out.extend(candidate(e.source()));
                }
            }
        }
        let candidates: Vec<_> = graph.graph.node_indices().filter_map(candidate).collect();
        let single_instance_name = candidates
            .iter()
            .filter_map(|&candidate| {
                name(candidate)
                    .filter(|name| single_instance_names.contains(name))
                    .map(|name| (candidate, name))
            })
            .collect();
        let requirement_names = options
            .keys()
            .filter_map(|&requirement| {
                let names: Vec<_> = requirement
                    .version_sets(interner)
                    .map(|version_set| interner.version_set_name(version_set))
                    .unique()
                    .collect();
                if let [name] = names.as_slice() {
                    Some((requirement, *name))
                } else {
                    None
                }
            })
            .collect();
        Self {
            options,
            requirement_names,
            requires,
            constrains: constrains
                .into_iter()
                .map(|(candidate, by_version_set)| {
                    (candidate, by_version_set.into_values().collect())
                })
                .collect(),
            single_instance_name,
            always_ruled_out,
            candidates,
        }
    }

    /// The candidates that cannot be installed when all of `specs` are, or
    /// `None` when `specs` cannot be installed together.
    fn ruled_out_given(&self, specs: &[Requirement]) -> Option<HashSet<Candidate>> {
        let mut ruled_out = self.always_ruled_out.clone();
        loop {
            let mut memo = HashMap::default();
            let installed_from: Vec<_> = specs
                .iter()
                .flat_map(|&spec| {
                    self.implied(spec, &ruled_out, &mut memo, &mut Vec::new())
                        .into_values()
                })
                .collect();
            if installed_from.iter().any(HashSet::is_empty) {
                return None;
            }
            let newly_ruled_out: Vec<_> = self
                .candidates
                .iter()
                .copied()
                .filter(|candidate| !ruled_out.contains(candidate))
                .filter(|&candidate| self.is_ruled_out(candidate, &ruled_out, &installed_from))
                .collect();
            if newly_ruled_out.is_empty() {
                return Some(ruled_out);
            }
            ruled_out.extend(newly_ruled_out);
        }
    }

    fn viable(&self, requirement: Requirement, ruled_out: &HashSet<Candidate>) -> Vec<Candidate> {
        self.options
            .get(&requirement)
            .into_iter()
            .flatten()
            .copied()
            .filter(|candidate| !ruled_out.contains(candidate))
            .collect()
    }

    fn is_ruled_out(
        &self,
        candidate: Candidate,
        ruled_out: &HashSet<Candidate>,
        installed_from: &[HashSet<Candidate>],
    ) -> bool {
        // A requirement without an installable candidate.
        let unsatisfiable_requirement = self.requires.get(&candidate).is_some_and(|requirements| {
            requirements
                .iter()
                .any(|&requirement| self.viable(requirement, ruled_out).is_empty())
        });
        // Another version of the same package is installed.
        let other_version_installed =
            self.single_instance_name
                .get(&candidate)
                .is_some_and(|name| {
                    installed_from.iter().any(|from| {
                        !from.contains(&candidate)
                            && from
                                .iter()
                                .all(|other| self.single_instance_name.get(other) == Some(name))
                    })
                });
        // A candidate this one constrains out is installed.
        let constrains_installed = self.constrains.get(&candidate).is_some_and(|constrained| {
            constrained.iter().any(|excluded| {
                installed_from
                    .iter()
                    .any(|from| from.iter().all(|other| excluded.contains(other)))
            })
        });
        unsatisfiable_requirement || other_version_installed || constrains_installed
    }

    /// Sets of candidates of which at least one must be installed for a requirement.
    /// If every alternative requires the same package with different ranges,
    /// their union is still required. Keep exact shared requirements too,
    /// including disjunctions between different package names. A cycle implies
    /// nothing more, which keeps the result a safe underestimate.
    fn implied(
        &self,
        requirement: Requirement,
        ruled_out: &HashSet<Candidate>,
        memo: &mut HashMap<Requirement, HashMap<ImpliedRequirement<N>, HashSet<Candidate>>>,
        visiting: &mut Vec<Requirement>,
    ) -> HashMap<ImpliedRequirement<N>, HashSet<Candidate>> {
        if let Some(implied) = memo.get(&requirement) {
            return implied.clone();
        }
        let candidates = self.viable(requirement, ruled_out);
        let mut implied = HashMap::default();
        implied.insert(
            ImpliedRequirement::Exact(requirement),
            candidates.iter().copied().collect::<HashSet<_>>(),
        );
        if let Some(&name) = self.requirement_names.get(&requirement) {
            implied.insert(
                ImpliedRequirement::Package(name),
                candidates.iter().copied().collect(),
            );
        }
        if visiting.contains(&requirement) {
            return implied;
        }
        visiting.push(requirement);
        let mut common: Option<HashMap<ImpliedRequirement<N>, HashSet<Candidate>>> = None;
        for candidate in candidates {
            let mut of_candidate: HashMap<_, HashSet<_>> = HashMap::default();
            for &required in self.requires.get(&candidate).into_iter().flatten() {
                for (key, options) in self.implied(required, ruled_out, memo, visiting) {
                    of_candidate.entry(key).or_default().extend(options);
                }
            }
            common = Some(match common {
                None => of_candidate,
                Some(mut common) => {
                    common.retain(|key, options| {
                        if let Some(required) = of_candidate.get(key) {
                            options.extend(required);
                            true
                        } else {
                            false
                        }
                    });
                    common
                }
            });
        }
        visiting.pop();
        for (key, options) in common.into_iter().flatten() {
            implied.entry(key).or_default().extend(options);
        }
        memo.insert(requirement, implied.clone());
        implied
    }
}

impl<I: Interner> fmt::Display for DisplayUnsat<'_, I> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let (top_level_missing, top_level_conflicts): (Vec<_>, _) = self
            .graph
            .graph
            .edges(self.graph.root_node)
            .partition(|e| self.missing_set.contains(&e.target()));

        if !top_level_missing.is_empty() {
            self.fmt_graph(f, &top_level_missing, false)?;
        }

        if !top_level_conflicts.is_empty() {
            let names = self.conflicting_names();
            match names.as_slice() {
                [] => writeln!(f, "The following packages are incompatible")?,
                [name] => writeln!(
                    f,
                    "The following packages are incompatible because they require conflicting versions of {name}"
                )?,
                [rest @ .., last] => writeln!(
                    f,
                    "The following packages are incompatible because they require conflicting versions of {} and {last}",
                    rest.join(", ")
                )?,
            }
            self.fmt_graph(f, &top_level_conflicts, true)?;

            // Conflicts caused by locked dependencies. Every `Lock` clause
            // produces its own root edge, one per forbidden candidate, so the
            // lines are deduplicated by the solvable that is locked.
            let mut reported_locked = HashSet::new();
            let mut lines = Vec::new();
            for e in self.graph.graph.edges(self.graph.root_node) {
                let conflict = match e.weight() {
                    ConflictEdge::Requires(_) => continue,
                    ConflictEdge::Conflict(conflict) => conflict,
                };

                // The only possible conflict at the root level is a Locked conflict
                match conflict {
                    &ConflictCause::Constrains(version_set_id) => {
                        lines.push(format!(
                            "the constraint {name} {version_set} cannot be fulfilled",
                            name = self
                                .interner
                                .display_name(self.interner.version_set_name(version_set_id)),
                            version_set = self.interner.display_version_set(version_set_id),
                        ));
                    }
                    &ConflictCause::ForbidMultipleInstances => {
                        unreachable!()
                    }
                    &ConflictCause::Locked(solvable_id) => {
                        if !reported_locked.insert(solvable_id) {
                            continue;
                        }
                        // A locked solvable that is itself excluded rules the
                        // package out entirely; the reason is part of the
                        // conflict, so report it instead of implying that the
                        // locked version would work.
                        match self.excluded_reason(solvable_id) {
                            Some(reason) => lines.push(format!(
                                "{} is locked, but it is excluded because {}",
                                self.interner.display_merged_solvables(&[solvable_id]),
                                self.interner.display_string(reason),
                            )),
                            None => lines.push(format!(
                                "{} is locked, but another version is required as reported above",
                                self.interner.display_merged_solvables(&[solvable_id]),
                            )),
                        }
                    }
                    ConflictCause::Excluded => continue,
                };
            }

            let indenter = Indenter::new(true);
            let mut lines = lines.into_iter().peekable();
            while let Some(line) = lines.next() {
                let indenter = indenter.push_level_with_order(match lines.peek() {
                    Some(_) => ChildOrder::HasRemainingSiblings,
                    None => ChildOrder::Last,
                });
                writeln!(f, "{}{line}", indenter.get_indent())?;
            }

            self.fmt_requested_conflicts(f)?;
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_indenter_without_top_level_indent() {
        let indenter = Indenter::new(false);

        let indenter = indenter.push_level_with_order(ChildOrder::Last);
        assert_eq!(indenter.get_indent(), "");

        let indenter = indenter.push_level_with_order(ChildOrder::Last);
        assert_eq!(indenter.get_indent(), "└─ ");
    }

    #[test]
    fn test_indenter_with_multiple_siblings() {
        let indenter = Indenter::new(true);

        let indenter = indenter.push_level_with_order(ChildOrder::Last);
        assert_eq!(indenter.get_indent(), "└─ ");

        let indenter = indenter.push_level_with_order(ChildOrder::HasRemainingSiblings);
        assert_eq!(indenter.get_indent(), "   ├─ ");

        let indenter = indenter.push_level_with_order(ChildOrder::Last);
        assert_eq!(indenter.get_indent(), "   │  └─ ");

        let indenter = indenter.push_level_with_order(ChildOrder::Last);
        assert_eq!(indenter.get_indent(), "   │     └─ ");

        let indenter = indenter.push_level_with_order(ChildOrder::HasRemainingSiblings);
        assert_eq!(indenter.get_indent(), "   │        ├─ ");
    }
}
