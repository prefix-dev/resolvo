//! An independent oracle for [`RandomProblem`]s: the problem's rules encoded
//! directly as CNF and handed to varisat, a SAT solver that shares no code
//! with resolvo. Like pubgrub's `SatResolve`, it is meant to be easy to check
//! by reading, not fast.

use resolvo::LogicalOperator;
use varisat::{CnfFormula, ExtendFormula, Lit, Solver, Var};

use super::model::{Condition, RandomProblem, Requirement, Solution, Solvable};

pub struct SatOracle {
    solver: Solver<'static>,
    /// One variable per solvable, true when the solvable is selected.
    variables: Vec<(Solvable, Var)>,
}

impl SatOracle {
    pub fn new(problem: &RandomProblem) -> Self {
        let mut formula = CnfFormula::new();
        let variables: Vec<(Solvable, Var)> = problem
            .solvables()
            .map(|(solvable, _)| (solvable, formula.new_var()))
            .collect();
        let mut encoder = Encoder {
            formula,
            variables: &variables,
        };

        for (package, body) in problem.packages() {
            let versions = encoder.variables_where(|solvable| solvable.package == package);
            for (solvable, var) in &versions {
                if body.excluded.contains(&solvable.version)
                    || body.locked.is_some_and(|locked| locked != solvable.version)
                {
                    encoder.formula.add_clause(&[var.negative()]);
                }
            }
            if !body.allow_multiple {
                for (index, (_, first)) in versions.iter().enumerate() {
                    for (_, second) in &versions[index + 1..] {
                        encoder
                            .formula
                            .add_clause(&[first.negative(), second.negative()]);
                    }
                }
            }
        }

        for requirement in &problem.roots {
            encoder.require(None, requirement);
        }
        for ((_, body), &(_, var)) in problem.solvables().zip(&variables) {
            for requirement in &body.requirements {
                encoder.require(Some(var), requirement);
            }
            for constraint in &body.constrains {
                let forbidden = encoder.variables_where(|other| {
                    other.package == constraint.package && !constraint.matches(other)
                });
                for (_, other) in forbidden {
                    encoder
                        .formula
                        .add_clause(&[var.negative(), other.negative()]);
                }
            }
        }

        let mut solver = Solver::new();
        solver.add_formula(&encoder.formula);
        Self { solver, variables }
    }

    /// Some valid selection, or `None` when the problem has no solution.
    pub fn find_solution(&mut self) -> Option<Solution> {
        self.solver.assume(&[]);
        if !self.solve() {
            return None;
        }
        let model = self.solver.model()?;
        Some(
            self.variables
                .iter()
                .filter(|(_, var)| model.contains(&var.positive()))
                .map(|&(solvable, _)| solvable)
                .collect(),
        )
    }

    /// Whether selecting exactly the solvables of `solution` satisfies every
    /// rule.
    pub fn accepts(&mut self, solution: &Solution) -> bool {
        let assumptions: Vec<Lit> = self
            .variables
            .iter()
            .map(|&(solvable, var)| var.lit(solution.contains(solvable)))
            .collect();
        self.solver.assume(&assumptions);
        self.solve()
    }

    fn solve(&mut self) -> bool {
        // Solving only fails when a proof is being written or the solver is
        // interrupted, and this oracle does neither.
        self.solver
            .solve()
            .expect("varisat cannot fail without proofs or interrupts")
    }
}

struct Encoder<'a> {
    formula: CnfFormula,
    variables: &'a [(Solvable, Var)],
}

impl Encoder<'_> {
    fn variables_where(&self, predicate: impl Fn(Solvable) -> bool) -> Vec<(Solvable, Var)> {
        self.variables
            .iter()
            .copied()
            .filter(|&(solvable, _)| predicate(solvable))
            .collect()
    }

    /// Adds: when `requirer` is selected (or always, for a root) and the
    /// condition holds, a solvable matching an alternative is selected.
    fn require(&mut self, requirer: Option<Var>, requirement: &Requirement) {
        let mut clause: Vec<Lit> = requirer.map(|var| var.negative()).into_iter().collect();
        if let Some(condition) = &requirement.condition {
            clause.push(self.condition(condition).negative());
        }
        clause.extend(
            self.variables_where(|solvable| requirement.is_satisfied_by(solvable))
                .into_iter()
                .map(|(_, var)| var.positive()),
        );
        self.formula.add_clause(&clause);
    }

    /// A variable that is forced true whenever `condition` holds. It may also
    /// be true when the condition does not hold, but conditions only appear
    /// negated, where a true variable only adds requirements, so this
    /// one-directional encoding keeps exactly the same solutions.
    fn condition(&mut self, condition: &Condition) -> Var {
        let result = self.formula.new_var();
        match condition {
            Condition::Spec(spec) => {
                for (_, var) in self.variables_where(|solvable| spec.matches(solvable)) {
                    self.formula
                        .add_clause(&[var.negative(), result.positive()]);
                }
            }
            Condition::Binary(operator, sides) => {
                let first = self.condition(&sides[0]);
                let second = self.condition(&sides[1]);
                match operator {
                    LogicalOperator::And => self.formula.add_clause(&[
                        first.negative(),
                        second.negative(),
                        result.positive(),
                    ]),
                    LogicalOperator::Or => {
                        self.formula
                            .add_clause(&[first.negative(), result.positive()]);
                        self.formula
                            .add_clause(&[second.negative(), result.positive()]);
                    }
                }
            }
        }
        result
    }
}
