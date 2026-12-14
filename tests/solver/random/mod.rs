//! Property tests on randomly generated problems, following pubgrub's
//! approach.
//!
//! - [`model`] describes a problem independently of the solver.
//! - [`strategy`] implements proptest's `Arbitrary` for [`RandomProblem`].
//! - [`validate`] checks a [`Solution`] against the model.
//! - [`sat`] decides solvability with varisat, an independent SAT solver.
//!
//! In debug builds every `decide()` call also verifies the decide queue's
//! bookkeeping invariants, so these tests cover that machinery as well.

mod model;
mod sat;
mod strategy;
mod validate;

use proptest::prelude::*;
use resolvo::{Problem, Solver, UnsolvableOrCancelled};

use model::{PackageIndex, RandomProblem, Solution, Solvable, Version};
use sat::SatOracle;

/// The outcome of solving a [`RandomProblem`] with resolvo.
#[derive(Debug)]
enum Resolution {
    Solved(Solution),
    /// The rendered conflict report.
    Unsolvable(String),
    Cancelled,
}

impl RandomProblem {
    fn resolve(&self, hint_dependencies_available: bool) -> Resolution {
        let mut provider = self.provider();
        provider.hint_dependencies_available = hint_dependencies_available;
        let requirements = self.root_requirements(&mut provider);
        let mut solver = Solver::new(provider);
        match solver.solve(Problem::new().requirements(requirements)) {
            Ok(solution) => {
                let pool = &solver.provider().pool;
                Resolution::Solved(
                    solution
                        .into_iter()
                        .map(|solvable| {
                            let solvable = pool.resolve_solvable(solvable);
                            Solvable {
                                package: PackageIndex::from_name(
                                    pool.resolve_package_name(solvable.name),
                                )
                                .expect("the provider only knows generated package names"),
                                version: Version(solvable.record.version),
                            }
                        })
                        .collect(),
                )
            }
            Err(UnsolvableOrCancelled::Unsolvable(conflict)) => {
                Resolution::Unsolvable(conflict.display_user_friendly(&solver).to_string())
            }
            Err(UnsolvableOrCancelled::Cancelled(_)) => Resolution::Cancelled,
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    /// Resolvo finds a solution exactly when varisat does, every solution
    /// follows the problem's rules, and reporting a conflict does not panic.
    #[test]
    fn resolvo_agrees_with_sat_oracle(problem in any::<RandomProblem>()) {
        let mut oracle = SatOracle::new(&problem);
        for hint_dependencies_available in [false, true] {
            match problem.resolve(hint_dependencies_available) {
                Resolution::Solved(solution) => {
                    if let Err(violation) = solution.validate(&problem) {
                        prop_assert!(false, "invalid solution {:?}: {}", solution, violation);
                    }
                    prop_assert!(
                        oracle.accepts(&solution),
                        "varisat rejects the solution {:?}",
                        solution
                    );
                }
                Resolution::Unsolvable(conflict) => {
                    let found = oracle.find_solution();
                    prop_assert!(
                        found.is_none(),
                        "resolvo reports a conflict but varisat found {:?}:\n{}",
                        found,
                        conflict
                    );
                }
                Resolution::Cancelled => prop_assert!(false, "the provider never cancels"),
            }
        }
    }
}
