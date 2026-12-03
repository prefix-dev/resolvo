//! Resolvo supports conditional dependencies. E.g. `foo REQUIRES bar IF baz is
//! selected`.
//!
//! In SAT terms we express the requirement `A requires B` as `¬A1 v B1 .. v
//! B99` where A1 is a candidate of package A and B1 through B99 are candidates
//! that match the requirement B. In logical terms we say, either we do not
//! select A1 or we select one of matching Bs.
//!
//! If we add a condition C to the requirement, e.g. `A requires B if C` we can
//! modify the requirement clause to `¬A1 v ¬(C) v B1 .. v B2`. In logical terms
//! we say, either we do not select A1 or we do not match the condition or we
//! select one of the matching Bs.
//!
//! The condition `C` however expands to another set of matching candidates
//! (e.g. `C1 v C2 v C3`). If we insert that into the formula we get,
//!
//!   `¬A1 v ¬(C1 v C2 v C3) v B1 .. v B2`
//!
//! which expands to
//!
//!   `¬A1 v ¬C1 ^ ¬C2 ^ ¬C3 v B1 .. v B2`
//!
//! This is not in CNF form (required for SAT clauses). For a single matching
//! candidate we can use `¬C1` directly. Otherwise we share a helper `H` per
//! version set and add `¬Cn v H` for each matching candidate. The requirement
//! becomes `¬A1 v ¬H v B1 .. v B2`.
//!
//! Only the implication from matching candidates to `H` is needed: conditions
//! use `H` negatively and the solver never decides helper variables. Thus `H`
//! is only propagated true by an installed matching candidate. A reverse
//! clause `¬H v C1 .. v Cn` would add work without restricting the solutions
//! projected onto solvables. This is the one-sided Plaisted-Greenbaum encoding.
//! In particular, no condition literal can install a non-matching candidate,
//! and matching and non-matching versions may coexist for multi-version packages.
//!
//! Helpers assigned during lazy encoding can be unassigned by a backtrack
//! that keeps their matching candidate installed. The solver re-derives those
//! implications before accepting a solution; see
//! [`crate::solver::SolverState::propagate_late_clause`].
//!
//! Conditions are expressed as boolean expression trees. Internally  they are
//! converted to Disjunctive Normal Form (DNF). A boolean expression is
//! in DNF if it is a **disjunction (OR)** of one or more **conjunctive clauses
//! (AND)**.
//!
//! We add a requires clause for each disjunction in the boolean expression. So
//! if we have the requirement `A requires B if C or D` we add requires clause
//! for `A requires B if C` and for `A requires B if D`.
//!
//! ## Lazy candidate loading
//!
//! To avoid fetching candidates for requirements whose condition never fires
//! the encoder may defer encoding a conditional requirement. When the encoder
//! reaches such a requirement and the condition does not yet hold, the
//! requirement is stored in [`crate::solver::SolverState::deferred_requirements`]
//! and its requirement candidates are *not* fetched. The solver loop checks
//! after each propagation whether any deferred condition has just started to
//! hold; if so, the corresponding entry is drained from the deferred map and
//! the encoder builds the requires clause exactly as the eager path would
//! have. See [`DeferredRequirement`] and [`condition_disjunct_holds`].
//!
//! Implications from unselected candidates stay in [`PendingConditionImplications`]
//! instead of allocating variables and clauses just for the condition. As with
//! lazy dependencies, selecting a candidate causes its implications to be encoded
//! before accepting a solution, even if its dependencies were already prefetched.
//! Once emitted, the clauses survive backtracking and enforce the condition on
//! subsequent selections as well.
//!
//! Conditions matching every enumerated version instead share a package-presence
//! helper. Each encoding batch links newly allocated members of that candidate
//! set, without registering pending implications for unreachable versions. This
//! is independent of at-most-one constraints, so multi-version and soft
//! requirements participate too. Explicit soft solvables outside the enumerated
//! set do not imply the helper merely by sharing its package name.
//!
//! If a selected candidate conflicts with a false condition helper, the encoder
//! emits the remaining matching candidates' implications in bulk. Backtracking
//! can then reject those versions together instead of retrying each one.

use std::num::NonZero;

use crate::solver::clause::Literal;
use crate::{
    Condition, ConditionId, ConditionalRequirement, DenseIndex, Interner, LogicalOperator,
    VariableId, VersionSetId,
    internal::solver_id::SolvableIdOrRoot,
    solver_id::{IdMap, SolverId},
};

/// One-based index of a pending implication in the packed list storage.
#[derive(Clone, Copy)]
struct PendingConditionId(NonZero<u32>);

/// Implications from unselected candidates to condition helpers.
/// The provider's ID layout indexes compact lists rather than allocating a
/// SAT variable and a watched clause for every matching version.
pub(crate) struct PendingConditionImplications<S: SolverId> {
    /// Head of each candidate's list, consumed when its implications are
    /// emitted. Backtracking does not undo the emitted clauses.
    by_candidate: S::Map<Option<(VariableId, Option<PendingConditionId>)>>,
    /// Overflow nodes: a gate and the previous implication for its candidate.
    /// A single implication fits in the head; additional ones use two 32-bit
    /// IDs per node without a heap allocation for each candidate's list.
    entries: Vec<(VariableId, Option<PendingConditionId>)>,
}

impl<S: SolverId> Default for PendingConditionImplications<S> {
    fn default() -> Self {
        Self {
            by_candidate: Default::default(),
            entries: Vec::new(),
        }
    }
}

impl<S: SolverId> PendingConditionImplications<S> {
    /// Records an implication to emit once `candidate` is selected.
    pub fn push(&mut self, candidate: S, gate: VariableId) {
        let previous = self.by_candidate.get(candidate).map(|entry| {
            self.entries.push(entry);
            let index = self
                .entries
                .len()
                .try_into()
                .expect("too many pending implications");
            PendingConditionId(NonZero::new(index).expect("entry indices start at one"))
        });
        self.by_candidate.set(candidate, Some((gate, previous)));
    }

    /// Drains a candidate's implications in registration order.
    pub fn take(&mut self, candidate: S) -> Vec<VariableId> {
        let Some(entry) = self.by_candidate.get(candidate) else {
            return Vec::new();
        };
        self.by_candidate.set(candidate, None);
        let mut next = Some(entry);
        let mut gates = Vec::new();
        while let Some((gate, previous)) = next {
            gates.push(gate);
            next = previous.map(|id| self.entries[id.0.get() as usize - 1]);
        }
        gates.reverse();
        gates
    }

    /// Whether selecting this candidate needs to emit condition implications.
    pub fn contains(&self, candidate: S) -> bool {
        self.by_candidate.get(candidate).is_some()
    }
}

/// An identifier that describes a group of version sets that are combined using
/// AND logical operators.
#[derive(Debug, Clone, Copy, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct DisjunctionId(NonZero<u32>);

impl DenseIndex for DisjunctionId {
    fn from_index(x: usize) -> Self {
        // Safe because we are guaranteed that the id is non-zero by adding 1.
        DisjunctionId(unsafe { NonZero::new_unchecked((x + 1) as u32) })
    }

    fn to_index(self) -> usize {
        (self.0.get() - 1) as usize
    }
}

pub struct Disjunction {
    /// The literals associated with this particular disjunction
    pub literals: Vec<Literal>,

    /// The top-level condition to which this disjunction belongs.
    pub _condition: ConditionId,
}

/// Converts from a boolean expression tree as described by `condition` to a
/// boolean formula in disjunctive normal form (DNF). Each inner Vec represents
/// a conjunction (AND group) and the outer Vec represents the disjunction (OR
/// group).
pub fn convert_conditions_to_dnf<I: Interner>(
    condition: ConditionId,
    interner: &I,
) -> Vec<Vec<VersionSetId>> {
    match interner.resolve_condition(condition) {
        Condition::Requirement(version_set) => vec![vec![version_set]],
        Condition::Binary(LogicalOperator::Or, lhs, rhs) => {
            let mut left_dnf = convert_conditions_to_dnf(lhs, interner);
            let mut right_dnf = convert_conditions_to_dnf(rhs, interner);
            left_dnf.append(&mut right_dnf);
            left_dnf
        }
        Condition::Binary(LogicalOperator::And, lhs, rhs) => {
            let left_dnf = convert_conditions_to_dnf(lhs, interner);
            let right_dnf = convert_conditions_to_dnf(rhs, interner);

            // Distribute AND over OR
            let mut result = Vec::new();
            for l in &left_dnf {
                for r in &right_dnf {
                    let mut merged = l.clone();
                    merged.extend(r.clone());
                    result.push(merged);
                }
            }
            result
        }
    }
}

/// One conjunct of a deferred condition disjunct. Captures the candidates
/// needed to decide whether the conjunct currently holds.
#[derive(Debug, Clone)]
pub(crate) struct DeferredConjunct<S> {
    /// The version set inside the condition that this conjunct represents.
    pub version_set: VersionSetId,
    /// Candidates whose installation makes the conjunct hold.
    pub matching: Vec<S>,
}

impl<S> DeferredConjunct<S> {
    /// Candidates whose positive decision indicates that this conjunct holds.
    pub fn candidates(&self) -> &[S] {
        &self.matching
    }
}

/// A conditional requirement whose condition did not yet hold at the moment
/// the encoder first reached it, and whose requirement candidates were
/// therefore not loaded eagerly.
///
/// Each deferred entry corresponds to a *single* disjunct of the condition's
/// DNF (a single `requires` clause in the encoding). Once that disjunct fires
/// the entry is drained from
/// [`crate::solver::SolverState::deferred_requirements`] and the requires
/// clause is built. An entry is never encoded twice: removal happens on first
/// fire.
#[derive(Debug)]
pub(crate) struct DeferredRequirement<S> {
    /// The solvable whose dependencies introduced this requirement.
    pub solvable_id: SolvableIdOrRoot<S>,
    /// The conditional requirement itself; carries the requirement that needs
    /// to be encoded once the condition fires.
    pub requirement: ConditionalRequirement,
    /// The condition that gates the requirement. Stored for use as the key in
    /// the deferred map and for re-querying the cache when encoding.
    pub condition: ConditionId,
    /// The single disjunct of the condition's DNF that gates this entry. A
    /// conjunction of `DeferredConjunct`; the disjunct holds when every
    /// conjunct holds (see [`condition_disjunct_holds`]).
    pub disjunct: Vec<DeferredConjunct<S>>,
}

/// Returns true if every conjunct in `disjunct` currently holds. A conjunct
/// holds when at least one of its `candidates()` solvables has been
/// positively decided in `is_positively_decided`. An empty disjunct (empty
/// conjunction) is treated as trivially holding.
pub(crate) fn condition_disjunct_holds<S: Copy>(
    disjunct: &[DeferredConjunct<S>],
    mut is_positively_decided: impl FnMut(S) -> bool,
) -> bool {
    disjunct.iter().all(|conjunct| {
        conjunct
            .candidates()
            .iter()
            .any(|&s| is_positively_decided(s))
    })
}
