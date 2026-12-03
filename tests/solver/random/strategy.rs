//! Proptest generation of [`RandomProblem`]s, through its [`Arbitrary`] impl.
//!
//! Proptest generates a [`RawProblem`] first, with packages and version bounds
//! as unresolved [`Index`]es, and [`RawProblem::build`] resolves them once it
//! knows which packages a spec may target and which versions they have.

use std::collections::BTreeMap;

use proptest::{option::Probability, prelude::*, sample::Index};
use resolvo::LogicalOperator;

use super::model::{
    Condition, Package, PackageIndex, PackageVersion, RandomProblem, Requirement, Spec, Version,
};

const MAX_PACKAGES: usize = 20;
const MAX_VERSION: u32 = 8;

/// Problems with up to 20 packages of up to 5 versions each, using unions,
/// conditions, constrains, and excluded, locked, favored, and multi-version
/// packages.
impl Arbitrary for RandomProblem {
    type Parameters = ();
    type Strategy = BoxedStrategy<Self>;

    fn arbitrary_with((): ()) -> Self::Strategy {
        any::<RawProblem>().prop_map(RawProblem::build).boxed()
    }
}

#[derive(Debug, Clone)]
struct RawProblem {
    packages: Vec<RawPackage>,
    roots: Vec<RawRequirement>,
    /// Like pubgrub's registry generator: when acyclic, packages only depend
    /// on packages with a lower index, so roots that target the highest
    /// indices produce deep dependency trees.
    acyclic: bool,
}

impl Arbitrary for RawProblem {
    type Parameters = ();
    type Strategy = BoxedStrategy<Self>;

    fn arbitrary_with((): ()) -> Self::Strategy {
        (
            prop::collection::vec(any::<RawPackage>(), 1..=MAX_PACKAGES),
            prop::collection::vec(any_with::<RawRequirement>(0.1.into()), 1..=3),
            prop::bool::weighted(0.75),
        )
            .prop_map(|(packages, roots, acyclic)| RawProblem {
                packages,
                roots,
                acyclic,
            })
            .boxed()
    }
}

#[derive(Debug, Clone)]
struct RawPackage {
    versions: BTreeMap<u32, RawVersion>,
    excluded: Vec<Index>,
    locked: Option<Index>,
    favored: Option<Index>,
    allow_multiple: bool,
}

impl Arbitrary for RawPackage {
    type Parameters = ();
    type Strategy = BoxedStrategy<Self>;

    fn arbitrary_with((): ()) -> Self::Strategy {
        (
            prop::collection::btree_map(1..=MAX_VERSION, any::<RawVersion>(), 1..=5),
            prop::collection::vec(any::<Index>(), 0..=1),
            prop::option::weighted(0.1, any::<Index>()),
            prop::option::weighted(0.1, any::<Index>()),
            prop::bool::weighted(0.15),
        )
            .prop_map(
                |(versions, excluded, locked, favored, allow_multiple)| RawPackage {
                    versions,
                    excluded,
                    locked,
                    favored,
                    allow_multiple,
                },
            )
            .boxed()
    }
}

#[derive(Debug, Clone)]
struct RawVersion {
    requirements: Vec<RawRequirement>,
    constrains: Vec<RawSpec>,
}

impl Arbitrary for RawVersion {
    type Parameters = ();
    type Strategy = BoxedStrategy<Self>;

    fn arbitrary_with((): ()) -> Self::Strategy {
        (
            prop::collection::vec(any_with::<RawRequirement>(0.25.into()), 0..=4),
            prop::collection::vec(any::<RawSpec>(), 0..=1),
        )
            .prop_map(|(requirements, constrains)| RawVersion {
                requirements,
                constrains,
            })
            .boxed()
    }
}

#[derive(Debug, Clone)]
struct RawRequirement {
    alternatives: Vec<RawSpec>,
    condition: Option<RawCondition>,
}

/// The parameter is the probability that the requirement has a condition.
impl Arbitrary for RawRequirement {
    type Parameters = Probability;
    type Strategy = BoxedStrategy<Self>;

    fn arbitrary_with(conditional: Probability) -> Self::Strategy {
        (
            prop::collection::vec(any::<RawSpec>(), 1..=2),
            prop::option::weighted(conditional, any::<RawCondition>()),
        )
            .prop_map(|(alternatives, condition)| RawRequirement {
                alternatives,
                condition,
            })
            .boxed()
    }
}

#[derive(Debug, Clone)]
struct RawCondition {
    first: RawSpec,
    second: Option<(LogicalOperator, RawSpec)>,
}

impl Arbitrary for RawCondition {
    type Parameters = ();
    type Strategy = BoxedStrategy<Self>;

    fn arbitrary_with((): ()) -> Self::Strategy {
        let operator = prop_oneof![Just(LogicalOperator::And), Just(LogicalOperator::Or)];
        (
            any::<RawSpec>(),
            prop::option::weighted(0.4, (operator, any::<RawSpec>())),
        )
            .prop_map(|(first, second)| RawCondition { first, second })
            .boxed()
    }
}

#[derive(Debug, Clone)]
struct RawSpec {
    package: Index,
    first_bound: Index,
    second_bound: Index,
}

impl Arbitrary for RawSpec {
    type Parameters = ();
    type Strategy = BoxedStrategy<Self>;

    fn arbitrary_with((): ()) -> Self::Strategy {
        any::<(Index, Index, Index)>()
            .prop_map(|(package, first_bound, second_bound)| RawSpec {
                package,
                first_bound,
                second_bound,
            })
            .boxed()
    }
}

/// Resolves raw choices against the versions each package has.
struct SpecBuilder {
    versions: Vec<Vec<Version>>,
}

impl SpecBuilder {
    fn package_count(&self) -> usize {
        self.versions.len()
    }

    /// Like pubgrub's generator, takes the bounds from versions `package`
    /// has, so a spec always matches at least one of them.
    fn spec(&self, package: PackageIndex, raw: &RawSpec) -> Spec {
        let versions = &self.versions[package.0];
        let first = raw.first_bound.index(versions.len());
        let second = raw.second_bound.index(versions.len());
        Spec {
            package,
            lower: versions[first.min(second)],
            upper: Version(versions[first.max(second)].0 + 1),
        }
    }

    /// A spec on any package.
    fn any_spec(&self, raw: &RawSpec) -> Spec {
        self.spec(PackageIndex(raw.package.index(self.package_count())), raw)
    }

    fn condition(&self, raw: &RawCondition) -> Condition {
        let first = Condition::Spec(self.any_spec(&raw.first));
        match &raw.second {
            Some((operator, second)) => Condition::Binary(
                *operator,
                Box::new([first, Condition::Spec(self.any_spec(second))]),
            ),
            None => first,
        }
    }

    /// A requirement whose alternatives target `0..dependency_count`.
    fn requirement(&self, raw: &RawRequirement, dependency_count: usize) -> Requirement {
        Requirement {
            alternatives: raw
                .alternatives
                .iter()
                .map(|spec| self.spec(PackageIndex(spec.package.index(dependency_count)), spec))
                .collect(),
            condition: raw.condition.as_ref().map(|raw| self.condition(raw)),
        }
    }

    /// A requirement on one of the three highest packages, the roots of the
    /// deepest trees when the registry is acyclic.
    fn root(&self, raw: &RawRequirement) -> Requirement {
        let count = self.package_count();
        Requirement {
            alternatives: raw
                .alternatives
                .iter()
                .map(|spec| {
                    let package = count - 1 - spec.package.index(count.min(3));
                    self.spec(PackageIndex(package), spec)
                })
                .collect(),
            condition: raw.condition.as_ref().map(|raw| self.condition(raw)),
        }
    }

    /// A constraint of `package` on any other package. A package constraining
    /// its own name trips a debug assertion (Constrains(A, A) yields two
    /// identical watch literals), so constrains never target their own package.
    fn constraint(&self, package: PackageIndex, raw: &RawSpec) -> Option<Spec> {
        let others = self.package_count().checked_sub(1).filter(|&n| n > 0)?;
        let mut target = raw.package.index(others);
        if target >= package.0 {
            target += 1;
        }
        Some(self.spec(PackageIndex(target), raw))
    }
}

impl RawProblem {
    fn build(self) -> RandomProblem {
        let specs = SpecBuilder {
            versions: self
                .packages
                .iter()
                .map(|raw| raw.versions.keys().copied().map(Version).collect())
                .collect(),
        };

        let packages = self
            .packages
            .iter()
            .enumerate()
            .map(|(index, raw)| {
                let package = PackageIndex(index);
                let dependency_count = if self.acyclic {
                    index
                } else {
                    specs.package_count()
                };
                let versions = raw
                    .versions
                    .iter()
                    .map(|(&version, body)| PackageVersion {
                        version: Version(version),
                        requirements: if dependency_count == 0 {
                            Vec::new()
                        } else {
                            body.requirements
                                .iter()
                                .map(|raw| specs.requirement(raw, dependency_count))
                                .collect()
                        },
                        constrains: body
                            .constrains
                            .iter()
                            .filter_map(|raw| specs.constraint(package, raw))
                            .collect(),
                    })
                    .collect::<Vec<_>>();
                let pick = |index: &Index| versions[index.index(versions.len())].version;
                Package {
                    excluded: raw.excluded.iter().map(pick).collect(),
                    locked: raw.locked.as_ref().map(pick),
                    favored: raw.favored.as_ref().map(pick),
                    allow_multiple: raw.allow_multiple,
                    versions,
                }
            })
            .collect();

        RandomProblem {
            packages,
            roots: self.roots.iter().map(|raw| specs.root(raw)).collect(),
        }
    }
}
