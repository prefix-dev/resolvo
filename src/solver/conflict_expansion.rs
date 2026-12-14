//! Decide when to encode the dependencies of alternatives before search selects them.
//!
//! # Why expand a package?
//!
//! A requires clause lists every matching candidate, even when the encoder has
//! not yet added clauses for the candidates' own dependencies. For direct root
//! requirements the encoder preloads all cheap candidates. For transitive
//! requirements it only follows the first candidate, and only if its dependencies
//! are cheap to obtain. This avoids encoding entire dependency trees for versions
//! that search never selects.
//!
//! The trade-off is that propagation cannot use a dependency it hasn't seen.
//! Suppose several versions of `A` require `B < 2`, but another requirement
//! forces `B >= 2`. Until the encoder adds those dependencies, the solver may
//! keep considering versions of `A` that cannot work. Encoding them together
//! lets propagation rule them out before search tries each one.
//!
//! # When to expand
//!
//! [`ConflictExpansion`] uses learned clauses as evidence that search keeps
//! revisiting a package. After at least 32 new clauses, the solver finishes
//! propagation before asking for alternatives. [`ConflictWindow`] examines all
//! clauses since the previous check, so a batch can contain more than 32.
//! Short searches pay no scanning cost.
//!
//! A package qualifies if two distinct clauses in the same window mention it.
//! A single clause mentioning ten versions of `A` still describes one conflict;
//! a second clause mentioning any version of `A` is evidence of repeated work.
//! The threshold is a heuristic: a mention does not prove the package caused
//! the conflict.
//!
//! # What expansion changes
//!
//! The expander scans the candidates registered in the package's at-most-one
//! constraint. It skips a package if no new candidates have been registered
//! since its last scan, even if the package appears in another window.
//!
//! The scan stops at the first unencoded candidate whose dependencies are
//! cached or marked available by the provider. One candidate is enough: the
//! encoder also queues its registered siblings for which the provider gave the
//! same availability hint. Versions outside the constraint are left alone.
//!
//! Expansion does not select a candidate or change the provider's preference
//! order. The extra clauses can change propagation and hence the search path.
//! Correctness does not depend on the heuristic: before accepting a solution,
//! the solver still encodes any outstanding dependencies of selected candidates
//! and any deferred requirements whose conditions have fired.

use ahash::HashMap;
use indexmap::IndexMap;

use super::{SolverCache, SolverState};
use crate::{
    DenseIndex, DependencyProvider,
    internal::{id::LearntClauseId, solver_id::SolvableIdOrRoot},
    solver_id::{IdSet, SolverId},
};

/// Tracks expansion across restarts of one hard or soft requirement. Each run
/// starts after the clauses learned while solving earlier requirements.
pub(super) struct ConflictExpansion<N> {
    /// Index of the first learned clause not yet examined.
    checkpoint: usize,
    /// Number of registered candidates at the last scan of each package.
    /// Unlike conflict counts, this survives window boundaries and restarts.
    scanned: HashMap<N, usize>,
}

impl<N: SolverId> ConflictExpansion<N> {
    pub(super) fn new(learnt_count: usize) -> Self {
        Self {
            checkpoint: learnt_count,
            scanned: HashMap::default(),
        }
    }

    /// Amortize scans over batches of conflicts, skipping easy solves entirely.
    pub(super) fn is_due(&self, learnt_count: usize) -> bool {
        const WINDOW_SIZE: usize = 32;
        learnt_count >= self.checkpoint + WINDOW_SIZE
    }

    /// Consume all clauses learned since the last check, including any extra
    /// conflicts learned before propagation reached a fixpoint. One candidate
    /// per package suffices because the encoder queues its reachable siblings.
    pub(super) fn take_alternatives<D: DependencyProvider<NameId = N>>(
        &mut self,
        state: &SolverState<D>,
        cache: &SolverCache<D>,
    ) -> Vec<SolvableIdOrRoot<D::SolvableId>> {
        let window = ConflictWindow::since(self.checkpoint, state, cache.provider());
        self.checkpoint = state.learnt_clauses.len();

        let mut alternatives = Vec::new();
        for name in window.repeated_packages() {
            let Some(tracker) = state.at_most_one_trackers.get(&name) else {
                continue;
            };
            // Registration is append-only. Rescan only when a new requirement
            // has made more candidates reachable.
            let size = tracker.variables.len();
            if self.scanned.insert(name, size) == Some(size) {
                continue;
            }
            if let Some(candidate) = tracker
                .variables
                .iter()
                .filter_map(|variable| variable.as_solvable(&state.variable_map))
                .find(|&id| {
                    !state.clauses_added_for_solvable.contains(id.into())
                        && cache.are_dependencies_available_for(id)
                })
            {
                alternatives.push(candidate.into());
            }
        }
        alternatives
    }
}

/// Packages in first-encounter order, so hash iteration cannot reorder expansion.
struct ConflictWindow<N>(IndexMap<N, Occurrences>);

/// Only the first clause ID matters: once a different clause mentions the
/// package, further mentions cannot change its eligibility in this window.
enum Occurrences {
    Once(LearntClauseId),
    Repeated,
}

impl<N: SolverId> ConflictWindow<N> {
    fn since<D: DependencyProvider<NameId = N>>(
        checkpoint: usize,
        state: &SolverState<D>,
        provider: &D,
    ) -> Self {
        let mut packages = IndexMap::new();
        for index in checkpoint..state.learnt_clauses.len() {
            let clause = LearntClauseId::from_index(index);
            for literal in &state.learnt_clauses[clause] {
                let Some(id) = literal.variable().as_solvable(&state.variable_map) else {
                    continue;
                };
                let name = provider.solvable_name(id);
                let entry = packages.entry(name).or_insert(Occurrences::Once(clause));
                if let Occurrences::Once(first) = entry
                    && *first != clause
                {
                    *entry = Occurrences::Repeated;
                }
            }
        }
        Self(packages)
    }

    fn repeated_packages(self) -> impl Iterator<Item = N> {
        self.0
            .into_iter()
            .filter_map(|(name, occurrences)| match occurrences {
                Occurrences::Once(_) => None,
                Occurrences::Repeated => Some(name),
            })
    }
}
