//! Checks a [`Solution`] against the rules of a [`RandomProblem`], without
//! using any solver code.

use super::model::{RandomProblem, Requirement, Solution};

impl Solution {
    /// Checks that this solution satisfies every rule of `problem`, and that
    /// every selected solvable is needed by a root or by another selected
    /// solvable. Returns a description of the first violation.
    pub fn validate(&self, problem: &RandomProblem) -> Result<(), String> {
        let selected = self.solvables();
        for (position, &solvable) in selected.iter().enumerate() {
            let earlier = &selected[..position];
            if earlier.contains(&solvable) {
                return Err(format!("{solvable} is selected twice"));
            }
            let Some(package) = problem.package(solvable.package) else {
                return Err(format!("{solvable} does not exist"));
            };
            if problem.version(solvable).is_none() {
                return Err(format!("{solvable} does not exist"));
            }
            if !package.allow_multiple
                && let Some(other) = earlier
                    .iter()
                    .find(|other| other.package == solvable.package)
            {
                return Err(format!("{other} and {solvable} are both selected"));
            }
            if package.excluded.contains(&solvable.version) {
                return Err(format!("{solvable} is excluded"));
            }
            if let Some(locked) = package.locked
                && locked != solvable.version
            {
                return Err(format!(
                    "{} is locked to {locked} but {solvable} is selected",
                    solvable.package
                ));
            }
        }

        // Requirements whose condition holds, paired with who requires them.
        let mut active: Vec<(String, &Requirement)> = problem
            .roots
            .iter()
            .map(|requirement| ("the root".to_string(), requirement))
            .collect();
        for &solvable in selected {
            let Some(body) = problem.version(solvable) else {
                continue;
            };
            for requirement in &body.requirements {
                active.push((solvable.to_string(), requirement));
            }
            for constraint in &body.constrains {
                if let Some(other) = selected.iter().find(|other| {
                    other.package == constraint.package && !constraint.matches(**other)
                }) {
                    return Err(format!(
                        "{solvable} constrains {constraint} but {other} is selected"
                    ));
                }
            }
        }
        active.retain(|(_, requirement)| {
            requirement
                .condition
                .as_ref()
                .is_none_or(|condition| condition.holds(self))
        });

        for (requirer, requirement) in &active {
            if !self.any(|solvable| requirement.is_satisfied_by(solvable)) {
                return Err(format!(
                    "{requirer} requires {requirement} but nothing selected matches"
                ));
            }
        }

        for &solvable in selected {
            if !active
                .iter()
                .any(|(_, requirement)| requirement.is_satisfied_by(solvable))
            {
                return Err(format!(
                    "{solvable} is selected but no active requirement matches it"
                ));
            }
        }

        Ok(())
    }
}
