//! A self-contained description of a generated problem. The validator and the
//! SAT oracle read the rules from here instead of from the solver, and
//! [`RandomProblem::provider`] turns them into a [`BundleBoxProvider`].

use std::fmt::{self, Display, Formatter};

use itertools::Itertools;
use resolvo::{ConditionalRequirement, LogicalOperator};

use super::super::BundleBoxProvider;

/// Position of a package in [`RandomProblem::packages`]. The provider names
/// the package `p{index}`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct PackageIndex(pub usize);

impl PackageIndex {
    /// Parses a provider package name back into its index.
    pub fn from_name(name: &str) -> Option<Self> {
        name.strip_prefix('p')?.parse().ok().map(Self)
    }
}

impl Display for PackageIndex {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "p{}", self.0)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Version(pub u32);

impl Display for Version {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// One version of one package.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Solvable {
    pub package: PackageIndex,
    pub version: Version,
}

impl Display for Solvable {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}={}", self.package, self.version)
    }
}

/// The solvables a solver selected, in the order it returned them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Solution(Vec<Solvable>);

impl Solution {
    pub fn solvables(&self) -> &[Solvable] {
        &self.0
    }

    pub fn contains(&self, solvable: Solvable) -> bool {
        self.0.contains(&solvable)
    }

    pub fn any(&self, predicate: impl Fn(Solvable) -> bool) -> bool {
        self.0.iter().any(|&solvable| predicate(solvable))
    }
}

impl FromIterator<Solvable> for Solution {
    fn from_iter<I: IntoIterator<Item = Solvable>>(iter: I) -> Self {
        Self(iter.into_iter().collect())
    }
}

/// The versions of `package` from `lower` up to but excluding `upper`.
#[derive(Debug, Clone)]
pub struct Spec {
    pub package: PackageIndex,
    pub lower: Version,
    pub upper: Version,
}

impl Spec {
    pub fn matches(&self, solvable: Solvable) -> bool {
        self.package == solvable.package && (self.lower..self.upper).contains(&solvable.version)
    }
}

impl Display for Spec {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{} {}..{}", self.package, self.lower, self.upper)
    }
}

#[derive(Debug, Clone)]
pub enum Condition {
    /// Holds when a selected solvable matches the spec.
    Spec(Spec),
    Binary(LogicalOperator, Box<[Condition; 2]>),
}

impl Condition {
    pub fn holds(&self, solution: &Solution) -> bool {
        match self {
            Condition::Spec(spec) => solution.any(|solvable| spec.matches(solvable)),
            Condition::Binary(LogicalOperator::And, sides) => {
                sides[0].holds(solution) && sides[1].holds(solution)
            }
            Condition::Binary(LogicalOperator::Or, sides) => {
                sides[0].holds(solution) || sides[1].holds(solution)
            }
        }
    }
}

impl Display for Condition {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Condition::Spec(spec) => spec.fmt(f),
            Condition::Binary(operator, sides) => {
                let operator = match operator {
                    LogicalOperator::And => "and",
                    LogicalOperator::Or => "or",
                };
                write!(f, "{} {operator} {}", sides[0], sides[1])
            }
        }
    }
}

/// A union of specs, required only while `condition` holds. Displays in the
/// syntax [`BundleBoxProvider::requirements`] parses.
#[derive(Debug, Clone)]
pub struct Requirement {
    pub alternatives: Vec<Spec>,
    pub condition: Option<Condition>,
}

impl Requirement {
    pub fn is_satisfied_by(&self, solvable: Solvable) -> bool {
        self.alternatives.iter().any(|spec| spec.matches(solvable))
    }
}

impl Display for Requirement {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.alternatives.iter().format(" | "))?;
        if let Some(condition) = &self.condition {
            write!(f, "; if {condition}")?;
        }
        Ok(())
    }
}

#[derive(Debug, Clone)]
pub struct PackageVersion {
    pub version: Version,
    pub requirements: Vec<Requirement>,
    pub constrains: Vec<Spec>,
}

#[derive(Debug, Clone)]
pub struct Package {
    pub versions: Vec<PackageVersion>,
    pub excluded: Vec<Version>,
    /// When set, the only version that may be selected.
    pub locked: Option<Version>,
    /// Tried first by the solver; does not change which solutions are valid.
    pub favored: Option<Version>,
    pub allow_multiple: bool,
}

#[derive(Debug, Clone)]
pub struct RandomProblem {
    pub packages: Vec<Package>,
    pub roots: Vec<Requirement>,
}

impl RandomProblem {
    pub fn packages(&self) -> impl Iterator<Item = (PackageIndex, &Package)> {
        self.packages
            .iter()
            .enumerate()
            .map(|(index, package)| (PackageIndex(index), package))
    }

    pub fn package(&self, package: PackageIndex) -> Option<&Package> {
        self.packages.get(package.0)
    }

    pub fn version(&self, solvable: Solvable) -> Option<&PackageVersion> {
        self.package(solvable.package)?
            .versions
            .iter()
            .find(|candidate| candidate.version == solvable.version)
    }

    /// Every version of every package, with its body.
    pub fn solvables(&self) -> impl Iterator<Item = (Solvable, &PackageVersion)> {
        self.packages().flat_map(|(package, body)| {
            body.versions.iter().map(move |version| {
                (
                    Solvable {
                        package,
                        version: version.version,
                    },
                    version,
                )
            })
        })
    }

    /// A provider that serves this problem's packages.
    pub fn provider(&self) -> BundleBoxProvider {
        let mut provider = BundleBoxProvider::new();
        for (package, body) in self.packages() {
            let name = package.to_string();
            for version in &body.versions {
                let requirements = version.requirements.iter().map(ToString::to_string);
                let constrains = version.constrains.iter().map(ToString::to_string);
                provider.add_package(
                    &name,
                    version.version.0.into(),
                    &requirements
                        .collect::<Vec<_>>()
                        .iter()
                        .map(String::as_str)
                        .collect::<Vec<_>>(),
                    &constrains
                        .collect::<Vec<_>>()
                        .iter()
                        .map(String::as_str)
                        .collect::<Vec<_>>(),
                );
            }
            for version in &body.excluded {
                provider.exclude(&name, version.0, "excluded");
            }
            if let Some(version) = body.locked {
                provider.set_locked(&name, version.0);
            }
            if let Some(version) = body.favored {
                provider.set_favored(&name, version.0);
            }
            if body.allow_multiple {
                provider.set_allow_multiple(&name);
            }
        }
        provider
    }

    /// The root requirements, interned in `provider`.
    pub fn root_requirements(
        &self,
        provider: &mut BundleBoxProvider,
    ) -> Vec<ConditionalRequirement> {
        let roots = self
            .roots
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>();
        provider.requirements(&roots.iter().map(String::as_str).collect::<Vec<_>>())
    }
}
