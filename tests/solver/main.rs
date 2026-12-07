mod bundle_box;

use std::io::{Write, stderr};

use bundle_box::{BundleBoxProvider, Pack};
use insta::assert_snapshot;
use itertools::Itertools;
use resolvo::{
    ConditionalRequirement, DependencyProvider, Interner, Problem, SolvableId, Solver,
    SolverConfig, UnsolvableOrCancelled, VersionSetId,
};
use tracing_test::traced_test;

/// Create a string from a [`Transaction`]
fn transaction_to_string(
    interner: &impl Interner<SolvableId = SolvableId>,
    solvables: &[SolvableId],
) -> String {
    use std::fmt::Write;
    let mut buf = String::new();
    for solvable in solvables
        .iter()
        .copied()
        .map(|s| interner.display_solvable(s).to_string())
        .sorted()
    {
        writeln!(buf, "{solvable}").unwrap();
    }

    buf
}

/// Unsat so that we can view the conflict
fn solve_unsat(mut provider: BundleBoxProvider, specs: &[&str]) -> String {
    let requirements = provider.requirements(specs);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    match solver.solve(problem) {
        Ok(_) => panic!("expected unsat, but a solution was found"),
        Err(UnsolvableOrCancelled::Unsolvable(conflict)) => {
            // Write the conflict graphviz to stderr
            let graph = conflict.graph(&solver);
            let mut output = stderr();
            writeln!(output, "UNSOLVABLE:").unwrap();
            graph
                .graphviz(&mut output, solver.provider(), true)
                .unwrap();
            writeln!(output, "\n").unwrap();

            // Format a user friendly error message
            conflict.display_user_friendly(&solver).to_string()
        }
        Err(UnsolvableOrCancelled::Cancelled(reason)) => *reason.downcast().unwrap(),
    }
}

/// Solve the problem and returns either a solution represented as a string or
/// an error string.
fn solve_snapshot(mut provider: BundleBoxProvider, specs: &[&str]) -> String {
    // The test dependency provider requires time support for sleeping
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .build()
        .unwrap();

    provider.sleep_before_return = true;

    let requirements = provider.requirements(specs);
    let mut solver = Solver::new(provider).with_runtime(runtime);
    let problem = Problem::new().requirements(requirements);
    match solver.solve(problem) {
        Ok(solvables) => transaction_to_string(solver.provider(), &solvables),
        Err(UnsolvableOrCancelled::Unsolvable(conflict)) => {
            // Write the conflict graphviz to stderr
            let graph = conflict.graph(&solver);
            let mut output = stderr();
            writeln!(output, "UNSOLVABLE:").unwrap();
            graph
                .graphviz(&mut output, solver.provider(), true)
                .unwrap();
            writeln!(output, "\n").unwrap();

            // Format a user friendly error message
            conflict.display_user_friendly(&solver).to_string()
        }
        Err(UnsolvableOrCancelled::Cancelled(reason)) => *reason.downcast().unwrap(),
    }
}

/// Test whether we can select a version, this is the most basic operation
#[test]
fn test_unit_propagation_1() {
    let mut provider = BundleBoxProvider::from_packages(&[("asdf", 1, vec![])]);
    let requirements = provider.requirements(&["asdf"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let pool = &solver.provider().pool;

    assert_eq!(solved.len(), 1);
    let solvable = pool.resolve_solvable(solved[0]);

    assert_eq!(pool.resolve_package_name(solvable.name), "asdf");
    assert_eq!(solvable.record.version, 1);
}

/// Test if we can also select a nested version
#[test]
fn test_unit_propagation_nested() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("asdf", 1u32, vec!["efgh"]),
        ("efgh", 4u32, vec![]),
        ("dummy", 6u32, vec![]),
    ]);
    let requirements = provider.requirements(&["asdf"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let pool = &solver.provider().pool;

    assert_eq!(solved.len(), 2);

    let solvable = pool.resolve_solvable(solved[0]);

    assert_eq!(pool.resolve_package_name(solvable.name), "asdf");
    assert_eq!(solvable.record.version, 1);

    let solvable = pool.resolve_solvable(solved[1]);

    assert_eq!(pool.resolve_package_name(solvable.name), "efgh");
    assert_eq!(solvable.record.version, 4);
}

/// Test if we can resolve multiple versions at once
#[test]
fn test_resolve_multiple() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("asdf", 1, vec![]),
        ("asdf", 2, vec![]),
        ("efgh", 4, vec![]),
        ("efgh", 5, vec![]),
    ]);
    let requirements = provider.requirements(&["asdf", "efgh"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let mut solved = solver.solve(problem).unwrap();
    let pool = &solver.provider().pool;

    assert_eq!(solved.len(), 2);
    solved.sort_by_key(|&s| pool.resolve_package_name(pool.resolve_solvable(s).name));

    let solvable = pool.resolve_solvable(solved[0]);

    assert_eq!(pool.resolve_package_name(solvable.name), "asdf");
    assert_eq!(solvable.record.version, 2);

    let solvable = pool.resolve_solvable(solved[1]);

    assert_eq!(pool.resolve_package_name(solvable.name), "efgh");
    assert_eq!(solvable.record.version, 5);
}

#[test]
fn test_resolve_with_concurrent_metadata_fetching() {
    let provider = BundleBoxProvider::from_packages(&[
        ("parent", 4, vec!["child1", "child2"]),
        ("child1", 3, vec![]),
        ("child2", 2, vec![]),
    ]);

    let max_concurrent_requests = provider.concurrent_requests_max.clone();

    let result = solve_snapshot(provider, &["parent"]);
    insta::assert_snapshot!(result);

    assert_eq!(2, max_concurrent_requests.get());
}

/// In case of a conflict the version should not be selected with the conflict
#[test]
#[traced_test]
fn test_resolve_with_conflict() {
    let provider = BundleBoxProvider::from_packages(&[
        ("asdf", 4, vec!["conflicting 1"]),
        ("asdf", 3, vec!["conflicting 0"]),
        ("efgh", 7, vec!["conflicting 0"]),
        ("efgh", 6, vec!["conflicting 0"]),
        ("conflicting", 1, vec![]),
        ("conflicting", 0, vec![]),
    ]);
    let result = solve_snapshot(provider, &["asdf", "efgh"]);
    insta::assert_snapshot!(result);
}

/// The non-existing package should not be selected
#[test]
#[traced_test]
fn test_resolve_with_nonexisting() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("asdf", 4, vec!["b"]),
        ("asdf", 3, vec![]),
        ("b", 1, vec!["idontexist"]),
    ]);
    let requirements = provider.requirements(&["asdf"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let pool = &solver.provider().pool;

    assert_eq!(solved.len(), 1);

    let solvable = pool.resolve_solvable(solved[0]);

    assert_eq!(pool.resolve_package_name(solvable.name), "asdf");
    assert_eq!(solvable.record.version, 3);
}

#[test]
#[traced_test]
fn test_resolve_with_nested_deps() {
    let mut provider = BundleBoxProvider::from_packages(&[
        (
            "apache-airflow",
            3,
            vec!["opentelemetry-api 2..4", "opentelemetry-exporter-otlp"],
        ),
        (
            "apache-airflow",
            2,
            vec!["opentelemetry-api 2..4", "opentelemetry-exporter-otlp"],
        ),
        ("apache-airflow", 1, vec![]),
        ("opentelemetry-api", 3, vec!["opentelemetry-sdk"]),
        ("opentelemetry-api", 2, vec![]),
        ("opentelemetry-api", 1, vec![]),
        ("opentelemetry-exporter-otlp", 1, vec!["opentelemetry-grpc"]),
        ("opentelemetry-grpc", 1, vec!["opentelemetry-api 1"]),
    ]);
    let requirements = provider.requirements(&["apache-airflow"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let pool = &solver.provider().pool;

    assert_eq!(solved.len(), 1);

    let solvable = pool.resolve_solvable(solved[0]);

    assert_eq!(pool.resolve_package_name(solvable.name), "apache-airflow");
    assert_eq!(solvable.record.version, 1);
}

#[test]
#[traced_test]
fn test_resolve_with_unknown_deps() {
    let mut provider = BundleBoxProvider::new();
    provider.add_package(
        "opentelemetry-api",
        Pack::new(3).with_unknown_deps(),
        &[],
        &[],
    );
    provider.add_package("opentelemetry-api", Pack::new(2), &[], &[]);
    let requirements = provider.requirements(&["opentelemetry-api"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let pool = &solver.provider().pool;

    assert_eq!(solved.len(), 1);

    let solvable = pool.resolve_solvable(solved[0]);

    assert_eq!(
        pool.resolve_package_name(solvable.name),
        "opentelemetry-api"
    );
    assert_eq!(solvable.record.version, 2);
}

#[test]
#[traced_test]
fn test_resolve_and_cancel() {
    let mut provider = BundleBoxProvider::new();
    provider.add_package(
        "opentelemetry-api",
        Pack::new(3).with_unknown_deps(),
        &[],
        &[],
    );
    provider.add_package(
        "opentelemetry-api",
        Pack::new(2).cancel_during_get_dependencies(),
        &[],
        &[],
    );
    let error = solve_unsat(provider, &["opentelemetry-api"]);
    insta::assert_snapshot!(error);
}

/// Locking a specific package version in this case a lower version namely `3`
/// should result in the higher package not being considered
#[test]
fn test_resolve_locked_top_level() {
    let mut provider =
        BundleBoxProvider::from_packages(&[("asdf", 4, vec![]), ("asdf", 3, vec![])]);
    provider.set_locked("asdf", 3);

    let requirements = provider.requirements(&["asdf"]);

    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let pool = &solver.provider().pool;

    assert_eq!(solved.len(), 1);
    let solvable_id = solved[0];
    assert_eq!(pool.resolve_solvable(solvable_id).record.version, 3);
}

/// Should ignore lock when it is not a top level package and a newer version
/// exists without it
#[test]
fn test_resolve_ignored_locked_top_level() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("asdf", 4, vec![]),
        ("asdf", 3, vec!["fgh"]),
        ("fgh", 1, vec![]),
    ]);

    provider.set_locked("fgh", 1);

    let requirements = provider.requirements(&["asdf"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let pool = &solver.provider().pool;

    assert_eq!(solved.len(), 1);
    let solvable = pool.resolve_solvable(solved[0]);

    assert_eq!(pool.resolve_package_name(solvable.name), "asdf");
    assert_eq!(solvable.record.version, 4);
}

/// Test checks if favoring without a conflict results in a package upgrade
#[test]
fn test_resolve_favor_without_conflict() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("a", 1, vec![]),
        ("a", 2, vec![]),
        ("b", 1, vec![]),
        ("b", 2, vec![]),
    ]);
    provider.set_favored("a", 1);
    provider.set_favored("b", 1);

    // Already installed: A=1; B=1
    let result = solve_snapshot(provider, &["a", "b 2"]);
    insta::assert_snapshot!(result, @r###"
        a=1
        b=2
        "###);
}

#[test]
fn test_resolve_favor_with_conflict() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("a", 1, vec!["c 1"]),
        ("a", 2, vec![]),
        ("b", 1, vec!["c 1"]),
        ("b", 2, vec!["c 2"]),
        ("c", 1, vec![]),
        ("c", 2, vec![]),
    ]);
    provider.set_favored("a", 1);
    provider.set_favored("b", 1);
    provider.set_favored("c", 1);

    let result = solve_snapshot(provider, &["a", "b 2"]);
    insta::assert_snapshot!(result, @r###"
        a=2
        b=2
        c=2
        "###);
}

#[test]
fn test_resolve_cyclic() {
    let mut provider =
        BundleBoxProvider::from_packages(&[("a", 2, vec!["b 0..10"]), ("b", 5, vec!["a 2..4"])]);
    let requirements = provider.requirements(&["a 0..100"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();

    let result = transaction_to_string(solver.provider(), &solved);
    insta::assert_snapshot!(result, @r###"
        a=2
        b=5
        "###);
}

#[test]
fn test_resolve_union_requirements() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("a", 1, vec![]),
        ("b", 1, vec![]),
        ("c", 1, vec!["a"]),
        ("d", 1, vec!["b"]),
        ("e", 1, vec!["a | b"]),
    ]);

    // Make d conflict with a=1
    provider.add_package("f", 1.into(), &["b"], &["a 2"]);

    let result = solve_snapshot(provider, &["c | d", "e", "f"]);
    assert_snapshot!(result, @r###"
        b=1
        d=1
        e=1
        f=1
        "###);
}

#[test]
fn test_unsat_locked_and_excluded() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("asdf", 1, vec!["c 2"]),
        ("c", 2, vec![]),
        ("c", 1, vec![]),
    ]);
    provider.set_locked("c", 1);
    insta::assert_snapshot!(solve_snapshot(provider, &["asdf"]));
}

/// A locked solvable that is itself excluded rules out the whole package:
/// the lock forbids every other candidate and the exclusion the locked one.
/// The conflict must surface the exclusion reason, otherwise the report
/// claims the locked version is required while hiding why it cannot be used.
#[test]
fn test_unsat_locked_solvable_is_excluded() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("c", 1, vec![]),
        ("c", 2, vec![]),
        ("c", 3, vec![]),
        ("c", 4, vec![]),
    ]);
    provider.set_locked("c", 1);
    provider.exclude("c", 1, "it is not available locally");
    insta::assert_snapshot!(solve_snapshot(provider, &["c"]), @"
    The following packages are incompatible
    └─ c * cannot be installed because there are no viable options:
       ├─ c 2 | 3 | 4
       └─ c 1 is excluded because it is not available locally
    └─ c 1 is locked, but it is excluded because it is not available locally
    ");
}

#[test]
#[tracing_test::traced_test]
fn test_unsat_no_candidates_for_child_1() {
    let provider = BundleBoxProvider::from_packages(&[("asdf", 1, vec!["c 2"]), ("c", 1, vec![])]);
    let error = solve_unsat(provider, &["asdf"]);
    insta::assert_snapshot!(error);
}

// A missing candidate need not have been filtered out by a root requirement.
// Neither a disjoint nor a compatible root range establishes why it is missing.
#[test]
fn test_unsat_no_candidates_with_root_requirement() {
    for specs in [
        &["asdf", "c 1", "d"][..],
        &["asdf", "c 1..4", "d"],
        &["asdf", "d"],
    ] {
        let provider = BundleBoxProvider::from_packages(&[
            ("asdf", 1, vec!["c 2"]),
            ("c", 1, vec![]),
            ("c", 3, vec![]),
            ("d", 1, vec![]),
        ]);
        let error = solve_unsat(provider, specs);
        insta::allow_duplicates! {
            insta::assert_snapshot!(error, @r"
            asdf * cannot be installed because there are no viable options:
            └─ asdf 1 would require
               └─ c >=2, <3, for which no candidates were found.
            ");
        }
    }
}

//
#[test]
fn test_unsat_no_candidates_for_child_2() {
    let provider = BundleBoxProvider::from_packages(&[("a", 41, vec!["B 0..20"])]);
    let error = solve_unsat(provider, &["a 0..1000"]);
    insta::assert_snapshot!(error);
}

// Versions requiring different versions of a missing dependency are each
// reported (conda/rattler#2476).
#[test]
fn test_unsat_no_candidates_distinct_requirements() {
    let provider = BundleBoxProvider::from_packages(&[
        ("a", 1, vec!["b 41..42"]),
        ("a", 2, vec!["b 41..42"]),
        ("a", 3, vec!["b 42..43"]),
        ("a", 4, vec!["b 43..44"]),
    ]);
    let error = solve_unsat(provider, &["a"]);
    insta::assert_snapshot!(error);
}

// Builds of one version that each require a different missing `b` would print
// the same line once per build, so they are reported together. `a 2` displays
// differently and keeps its own line.
#[test]
fn test_unsat_no_candidates_merges_builds_of_the_same_version() {
    let mut provider = BundleBoxProvider::new();
    provider.add_package("a", Pack::new(3).with_build("x"), &["b 1..2"], &[]);
    provider.add_package("a", Pack::new(3).with_build("y"), &["b 2..3"], &[]);
    provider.add_package("a", Pack::new(3).with_build("z"), &["b 3..4"], &[]);
    provider.add_package("a", Pack::new(2), &["b 5..6"], &[]);
    let error = solve_unsat(provider, &["a"]);
    insta::assert_snapshot!(error);
}

#[test]
fn test_unsat_missing_top_level_dep_1() {
    let provider = BundleBoxProvider::from_packages(&[("asdf", 1, vec![])]);
    let error = solve_unsat(provider, &["fghj"]);
    insta::assert_snapshot!(error);
}

#[test]
fn test_unsat_missing_top_level_dep_2() {
    let provider = BundleBoxProvider::from_packages(&[("a", 41, vec!["b 15"]), ("b", 15, vec![])]);
    let error = solve_unsat(provider, &["a 41", "b 14"]);
    insta::assert_snapshot!(error);
}

#[test]
#[tracing_test::traced_test]
fn test_unsat_after_backtracking() {
    let provider = BundleBoxProvider::from_packages(&[
        ("b", 7, vec!["d 1"]),
        ("b", 6, vec!["d 1"]),
        ("c", 1, vec!["d 2"]),
        ("c", 2, vec!["d 2"]),
        ("d", 2, vec![]),
        ("d", 1, vec![]),
        ("e", 1, vec![]),
        ("e", 2, vec![]),
    ]);

    let error = solve_unsat(provider, &["b", "c", "e"]);
    insta::assert_snapshot!(error);
}

#[test]
fn test_unsat_incompatible_root_requirements() {
    let provider = BundleBoxProvider::from_packages(&[("a", 2, vec![]), ("a", 5, vec![])]);
    let error = solve_unsat(provider, &["a 0..4", "a 5..10"]);
    insta::assert_snapshot!(error);
}

/// A candidate names the versions it is actually up against, not every other
/// version of itself that appears somewhere in the report.
#[test]
fn test_unsat_conflicting_versions_name_their_own_branch() {
    // Every version of `app` needs both `helper` and a version of `node` that no
    // version of `helper` can live with, so all five versions of `node` end up in
    // the report. The two `helper` versions are alternatives though, so the `node`
    // versions they ask for never have to hold at the same time.
    let provider = BundleBoxProvider::from_packages(&[
        ("node", 1, vec![]),
        ("node", 2, vec![]),
        ("node", 3, vec![]),
        ("node", 4, vec![]),
        ("node", 5, vec![]),
        ("helper", 1, vec!["node 1..2"]),
        ("helper", 2, vec!["node 2..3"]),
        ("app", 1, vec!["helper", "node 3..4"]),
        ("app", 2, vec!["helper", "node 4..5"]),
        ("app", 3, vec!["helper", "node 5..6"]),
    ]);
    let error = solve_unsat(provider, &["app"]);
    insta::assert_snapshot!(error);
}

/// A candidate with many versions names the *requirement* it conflicts with,
/// rather than spelling out the versions that requirement resolves to.
#[test]
fn test_unsat_many_conflicting_versions_name_the_requirement() {
    // `helper` accepts a wide range of `node`, so those versions are reported as
    // one long list, while each `app` version pins a `node` of its own.
    let provider = BundleBoxProvider::from_packages(&[
        ("node", 1, vec![]),
        ("node", 2, vec![]),
        ("node", 3, vec![]),
        ("node", 4, vec![]),
        ("node", 5, vec![]),
        ("node", 6, vec![]),
        ("node", 7, vec![]),
        ("node", 8, vec![]),
        ("node", 10, vec![]),
        ("node", 11, vec![]),
        ("node", 12, vec![]),
        ("helper", 1, vec!["node 1..9"]),
        ("app", 1, vec!["helper", "node 10..11"]),
        ("app", 2, vec!["helper", "node 11..12"]),
        ("app", 3, vec!["helper", "node 12..13"]),
    ]);
    let error = solve_unsat(provider, &["app"]);
    insta::assert_snapshot!(error);
}

/// The subtree of a candidate that a great many parents require is spelled out
/// under the first few of them, and pointed at from the rest.
#[test]
fn test_unsat_repeated_subtrees_are_cut_off() {
    // All six versions of `app` require `helper`, whose subtree would otherwise be
    // repeated in full six times.
    let provider = BundleBoxProvider::from_packages(&[
        ("node", 1, vec![]),
        ("node", 2, vec![]),
        ("node", 3, vec![]),
        ("node", 4, vec![]),
        ("node", 5, vec![]),
        ("node", 6, vec![]),
        ("node", 7, vec![]),
        ("helper", 1, vec!["node 1..2"]),
        ("app", 1, vec!["helper", "node 2..3"]),
        ("app", 2, vec!["helper", "node 3..4"]),
        ("app", 3, vec!["helper", "node 4..5"]),
        ("app", 4, vec!["helper", "node 5..6"]),
        ("app", 5, vec!["helper", "node 6..7"]),
        ("app", 6, vec!["helper", "node 7..8"]),
    ]);
    let error = solve_unsat(provider, &["app"]);
    insta::assert_snapshot!(error);
}

#[test]
fn test_unsat_bluesky_conflict() {
    let provider = BundleBoxProvider::from_packages(&[
        ("suitcase-utils", 54, vec![]),
        ("suitcase-utils", 53, vec![]),
        (
            "bluesky-widgets",
            42,
            vec![
                "bluesky-live 0..10",
                "numpy 0..10",
                "python 0..10",
                "suitcase-utils 0..54",
            ],
        ),
        ("bluesky-live", 1, vec![]),
        ("numpy", 1, vec![]),
        ("python", 1, vec![]),
    ]);
    let error = solve_unsat(
        provider,
        &["bluesky-widgets 0..100", "suitcase-utils 54..100"],
    );
    insta::assert_snapshot!(error);
}

#[test]
fn test_unsat_pubgrub_article() {
    // Taken from the pubgrub article: https://nex3.medium.com/pubgrub-2fb6470504f
    let provider = BundleBoxProvider::from_packages(&[
        ("menu", 15, vec!["dropdown 2..3"]),
        ("menu", 10, vec!["dropdown 1..2"]),
        ("dropdown", 2, vec!["icons 2"]),
        ("dropdown", 1, vec!["intl 3"]),
        ("icons", 2, vec![]),
        ("icons", 1, vec![]),
        ("intl", 5, vec![]),
        ("intl", 3, vec![]),
    ]);
    let error = solve_unsat(provider, &["menu", "icons 1", "intl 5"]);
    insta::assert_snapshot!(error);
}

#[test]
fn test_unsat_applies_graph_compression() {
    let provider = BundleBoxProvider::from_packages(&[
        ("a", 10, vec!["b"]),
        ("a", 9, vec!["b"]),
        ("b", 100, vec!["c 0..100"]),
        ("b", 42, vec!["c 0..100"]),
        ("c", 103, vec![]),
        ("c", 101, vec![]),
        ("c", 100, vec![]),
        ("c", 99, vec![]),
    ]);
    let error = solve_unsat(provider, &["a", "c 101..104"]);
    insta::assert_snapshot!(error);
}

#[test]
fn test_unsat_constrains() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("a", 10, vec!["b 50..100"]),
        ("a", 9, vec!["b 50..100"]),
        ("b", 50, vec![]),
        ("b", 42, vec![]),
    ]);

    provider.add_package("c", 10.into(), &[], &["b 0..50"]);
    provider.add_package("c", 8.into(), &[], &["b 0..50"]);
    let error = solve_unsat(provider, &["a", "c"]);
    insta::assert_snapshot!(error);
}

#[test]
fn test_unsat_shared_dependency_reported_once() {
    // Modeled on prefix-dev/resolvo#252: two builds of hdf5 reach the same
    // libgfortran candidate, once directly and once through mpich.
    let mut provider = BundleBoxProvider::from_packages(&[
        ("hdf5", 2, vec!["mpich", "libgfortran5 13..20"]),
        ("hdf5", 1, vec!["libgfortran 5", "libgfortran5 13..20"]),
        ("mpich", 1, vec!["libgfortran 5"]),
        ("libgfortran", 5, vec![]),
    ]);
    provider.add_package("libgfortran5", 15.into(), &[], &["libgfortran 15..16"]);
    provider.add_package("libgfortran5", 14.into(), &[], &["libgfortran 14..15"]);
    let error = solve_unsat(provider, &["hdf5"]);
    insta::assert_snapshot!(error);
}

#[test]
fn test_unsat_cyclic_dependencies() {
    // Shape of conda/rattler#3194: every b requires c, and c requires b in two
    // ranges that rule each other out. Following requirements through the
    // cycle must end, and the report must still name both ranges.
    let provider = BundleBoxProvider::from_packages(&[
        ("b", 1, vec!["c"]),
        ("b", 2, vec!["c"]),
        ("c", 1, vec!["b 2..100", "b 0..2"]),
    ]);
    let error = solve_unsat(provider, &["b"]);
    insta::assert_snapshot!(error);
}

#[test]
fn test_unsat_cycle_closed_by_constraint() {
    // From a comment on prefix-dev/resolvo#314: a requires b and b requires a,
    // so the report reaches a again below itself, and c rules out a with a
    // constraint instead of a requirement.
    let mut provider = BundleBoxProvider::new();
    provider.add_package("a", 2.into(), &["b"], &[]);
    provider.add_package("b", 4.into(), &["c", "a"], &[]);
    provider.add_package("c", 4.into(), &[], &["a 0..1"]);
    let error = solve_unsat(provider, &["a | b"]);
    insta::assert_snapshot!(error);
}

#[test]
fn test_unsat_shared_layers_reported_once() {
    // From a comment on prefix-dev/resolvo#314: both packages of each layer
    // require the next layer, so drawing a shared subtree for every branch
    // that reaches it doubles the report with each layer.
    let provider = BundleBoxProvider::from_packages(&[
        ("x0", 1, vec!["x1 | y1"]),
        ("y0", 1, vec!["x1 | y1"]),
        ("x1", 1, vec!["x2 | y2"]),
        ("y1", 1, vec!["x2 | y2"]),
        ("x2", 1, vec!["missing"]),
        ("y2", 1, vec!["missing"]),
    ]);
    let error = solve_unsat(provider, &["x0 | y0"]);
    insta::assert_snapshot!(error);
}

#[test]
fn test_unsat_names_every_root_requirement_involved() {
    // Shape of prefix-dev/resolvo#252: the user pins libhwloc, and the only
    // mpich build that avoids the old libgfortran needs a newer libhwloc. The
    // problem is solvable without the libhwloc pin, so the report must
    // mention it.
    let mut provider = BundleBoxProvider::from_packages(&[
        ("hdf5", 2, vec!["mpich", "libgfortran5 151..1000"]),
        ("hdf5", 1, vec!["libgfortran 5..6"]),
        ("mpich", 4, vec!["libhwloc 212..213"]),
        ("mpich", 3, vec!["libgfortran 5..6"]),
        ("libgfortran", 5, vec![]),
        ("libgfortran", 143, vec![]),
        ("libgfortran", 151, vec![]),
        ("libhwloc", 211, vec![]),
        ("libhwloc", 212, vec![]),
    ]);
    provider.add_package("libgfortran5", 151.into(), &[], &["libgfortran 151..152"]);
    provider.add_package("libgfortran5", 143.into(), &[], &["libgfortran 143..144"]);
    let error = solve_unsat(
        provider,
        &["hdf5", "libhwloc 211..212", "libgfortran5 143..1000"],
    );
    insta::assert_snapshot!(error);
}

#[test]
fn test_unsat_names_only_requirements_that_conflict() {
    // Each numpy needs a different python. numpy 200 works with the python
    // pin, so only scipy, whose numpy range needs an older python, conflicts
    // with it; `numpy *` conflicts with nothing, since dropping scipy solves
    // the problem.
    let provider = BundleBoxProvider::from_packages(&[
        ("python", 312, vec![]),
        ("python", 311, vec![]),
        ("python", 310, vec![]),
        ("python", 39, vec![]),
        ("numpy", 200, vec!["python 312..313"]),
        ("numpy", 126, vec!["python 311..312"]),
        ("numpy", 125, vec!["python 310..311"]),
        ("numpy", 124, vec!["python 39..40"]),
        ("scipy", 303, vec!["numpy 124..127"]),
        ("scipy", 302, vec!["numpy 124..127"]),
        ("scipy", 301, vec!["numpy 124..127"]),
    ]);
    let error = solve_unsat(provider, &["python 312..313", "numpy", "scipy"]);
    insta::assert_snapshot!(error);
}

#[test]
fn test_unsat_names_conflicts_through_different_dependency_ranges() {
    // Every gcc build requires a different gcc_impl, but all of them rule
    // out the newer pytorch's triton. pyarrow rules out the older pytorch.
    let mut provider = BundleBoxProvider::from_packages(&[
        ("gcc", 15, vec!["gcc_impl 15"]),
        ("gcc", 16, vec!["gcc_impl 16"]),
        ("gcc_impl", 15, vec![]),
        ("gcc_impl", 16, vec![]),
        ("pytorch", 1, vec!["protobuf 1"]),
        ("pytorch", 2, vec!["triton"]),
        ("pyarrow", 1, vec!["protobuf 2"]),
        ("protobuf", 1, vec![]),
        ("protobuf", 2, vec![]),
    ]);
    provider.add_package("triton", 1.into(), &[], &["gcc_impl 0..15"]);
    let error = solve_unsat(provider, &["pytorch", "pyarrow", "gcc"]);
    insta::assert_snapshot!(error);
}

#[test]
fn test_unsat_closes_branch_when_option_reported_above() {
    // python 6 is explained under `x 2`, so of the options of `python 6..8`
    // only python 7 is printed, and it must close the branch.
    let provider = BundleBoxProvider::from_packages(&[
        ("python", 9, vec![]),
        ("python", 7, vec![]),
        ("python", 6, vec![]),
        ("x", 2, vec!["python 6..7"]),
        ("x", 1, vec!["python 6..8"]),
    ]);
    let error = solve_unsat(provider, &["x", "python 9..10"]);
    insta::assert_snapshot!(error);
}

#[test]
fn test_unsat_tells_apart_builds_of_the_same_version() {
    // Both builds of `a 3` fail, each through a different `d`, so they are
    // listed apart. Without their builds both lines would read
    // `a 3 would require`.
    let mut provider = BundleBoxProvider::new();
    provider.add_package("a", Pack::new(3).with_build("x"), &["d 1..2"], &[]);
    provider.add_package("a", Pack::new(3).with_build("y"), &["d 2..3"], &[]);
    for version in 1..=3 {
        provider.add_package("d", Pack::new(version), &[], &[]);
    }
    let error = solve_unsat(provider, &["a 3..4", "d 3..4"]);
    insta::assert_snapshot!(error);
}

#[test]
fn test_unsat_refers_back_to_option_reported_by_sibling() {
    // `p 1` is an option of `p *`, but it is also explained inside the
    // subtree of its sibling `p 2`, which prints first. Its own line refers
    // back to that instead of being dropped, which would leave the branch
    // without a closing `└─`.
    let provider = BundleBoxProvider::from_packages(&[
        ("p", 2, vec!["q"]),
        ("p", 1, vec!["z 2..3"]),
        ("q", 1, vec!["p 1..2"]),
        ("z", 1, vec![]),
        ("z", 2, vec![]),
    ]);
    let error = solve_unsat(provider, &["p", "z 1..2"]);
    insta::assert_snapshot!(error);
}

#[test]
fn test_unsat_blames_transitive_side() {
    // The directly requested `b` stays the fixed point of the explanation and
    // the versions that `a` needs through `c` are blamed, whatever the order
    // of the specs. Before, swapping the specs blamed the user's `b 0..3`.
    let provider = || {
        BundleBoxProvider::from_packages(&[
            ("a", 2, vec!["c"]),
            ("a", 1, vec!["c"]),
            ("c", 2, vec!["b 5..10"]),
            ("c", 1, vec!["b 6..10"]),
            ("b", 1, vec![]),
            ("b", 2, vec![]),
            ("b", 5, vec![]),
            ("b", 6, vec![]),
        ])
    };
    let first = solve_unsat(provider(), &["a", "b 0..3"]);
    let second = solve_unsat(provider(), &["b 0..3", "a"]);
    for error in [&first, &second] {
        assert!(
            error.contains("b 5, which conflicts with b >=0, <3 (A)"),
            "{error}"
        );
        assert!(
            error.contains("b 6, which conflicts with b >=0, <3 (A)"),
            "{error}"
        );
        assert!(!error.contains("b 1 | 2, which conflicts"), "{error}");
    }
}

#[test]
fn test_unsat_blame_does_not_depend_on_spec_order() {
    // Both specs are requested directly, so neither is closer to the root.
    // The side with the version the provider prefers, `a 4`, is kept whatever
    // the order of the specs, and so is `a 3`, which satisfies the same spec.
    // Before, the side that was blamed swapped with the specs.
    let provider = || {
        BundleBoxProvider::from_packages(&[
            ("a", 1, vec![]),
            ("a", 2, vec![]),
            ("a", 3, vec![]),
            ("a", 4, vec![]),
        ])
    };
    let first = solve_unsat(provider(), &["a 0..3", "a 3..5"]);
    let second = solve_unsat(provider(), &["a 3..5", "a 0..3"]);
    for error in [&first, &second] {
        assert!(
            error.contains("a 1 | 2, which conflicts with a >=3, <5 (A)"),
            "{error}"
        );
        assert!(!error.contains("a 3 | 4, which conflicts"), "{error}");
    }
}

#[test]
#[tracing_test::traced_test]
fn test_unsat_constrains_2() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("a", 1, vec!["b"]),
        ("a", 2, vec!["b"]),
        ("b", 1, vec!["c 1"]),
        ("b", 2, vec!["c 2"]),
    ]);

    provider.add_package("c", 1.into(), &[], &["a 3"]);
    provider.add_package("c", 2.into(), &[], &["a 3"]);
    let error = solve_unsat(provider, &["a"]);
    insta::assert_snapshot!(error);
}

#[test]
fn test_missing_dep() {
    let provider = BundleBoxProvider::from_packages(&[("a", 2, vec!["missing"]), ("a", 1, vec![])]);
    insta::assert_snapshot!(solve_snapshot(provider, &["a"]));
}

#[test]
#[tracing_test::traced_test]
fn test_no_backtracking() {
    let provider = BundleBoxProvider::from_packages(&[
        ("quetz-server", 2, vec!["pydantic 10..20"]),
        ("quetz-server", 1, vec!["pydantic 0..10"]),
        ("pydantic", 1, vec![]),
        ("pydantic", 2, vec![]),
        ("pydantic", 3, vec![]),
        ("pydantic", 4, vec![]),
        ("pydantic", 5, vec![]),
        ("pydantic", 6, vec![]),
        ("pydantic", 7, vec![]),
        ("pydantic", 8, vec![]),
        ("pydantic", 9, vec![]),
        ("pydantic", 10, vec![]),
        ("pydantic", 11, vec![]),
        ("pydantic", 12, vec![]),
        ("pydantic", 13, vec![]),
        ("pydantic", 14, vec![]),
    ]);
    insta::assert_snapshot!(solve_snapshot(
        provider,
        &["quetz-server", "pydantic 0..10"]
    ));
}

#[test]
#[tracing_test::traced_test]
fn test_incremental_crash() {
    let provider = BundleBoxProvider::from_packages(&[
        ("a", 3, vec!["missing"]),
        ("a", 2, vec!["missing"]),
        ("a", 1, vec!["b"]),
        ("b", 2, vec!["a 2..4"]),
        ("b", 1, vec![]),
    ]);
    insta::assert_snapshot!(solve_snapshot(provider, &["a"]));
}

#[test]
#[traced_test]
fn test_excluded() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("a", 2, vec!["b"]),
        ("a", 1, vec!["c"]),
        ("b", 1, vec![]),
        ("c", 1, vec![]),
    ]);
    provider.exclude("b", 1, "it is externally excluded");
    provider.exclude("c", 1, "it is externally excluded");
    insta::assert_snapshot!(solve_snapshot(provider, &["a"]));
}

#[test]
fn test_merge_excluded() {
    let mut provider = BundleBoxProvider::from_packages(&[("a", 1, vec![]), ("a", 2, vec![])]);
    provider.exclude("a", 1, "it is externally excluded");
    provider.exclude("a", 2, "it is externally excluded");
    insta::assert_snapshot!(solve_snapshot(provider, &["a"]));
}

#[test]
#[traced_test]
fn test_merge_installable() {
    let provider = BundleBoxProvider::from_packages(&[
        ("a", 1, vec![]),
        ("a", 2, vec![]),
        ("a", 3, vec![]),
        ("a", 4, vec![]),
    ]);
    insta::assert_snapshot!(solve_snapshot(provider, &["a 0..3", "a 3..5"]));
}

#[test]
fn test_root_excluded() {
    let mut provider = BundleBoxProvider::from_packages(&[("a", 1, vec![])]);
    provider.exclude("a", 1, "it is externally excluded");
    insta::assert_snapshot!(solve_snapshot(provider, &["a"]));
}

#[test]
fn test_constraints() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("a", 1, vec!["b 0..10"]),
        ("b", 1, vec![]),
        ("b", 2, vec![]),
        ("c", 1, vec![]),
    ]);
    let requirements = provider.requirements(&["a 0..10"]);
    let constraints = provider.version_sets(&["b 1..2", "c"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new()
        .requirements(requirements)
        .constraints(constraints);
    let solved = solver.solve(problem).unwrap();

    let result = transaction_to_string(solver.provider(), &solved);
    insta::assert_snapshot!(result, @r###"
        a=1
        b=1
        "###);
}

#[test]
fn test_solve_with_additional() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("a", 1, vec!["b 0..10"]),
        ("b", 1, vec![]),
        ("b", 2, vec![]),
        ("c", 1, vec![]),
        ("d", 1, vec![]),
        ("e", 1, vec!["d"]),
        ("locked", 1, vec![]),
        ("locked", 2, vec![]),
    ]);

    provider.set_locked("locked", 2);

    let requirements = provider.requirements(&["a 0..10"]);
    let constraints = provider.version_sets(&["b 1..2", "c"]);

    let extra_solvables = [
        provider.solvable_id("b", 2),
        provider.solvable_id("c", 1),
        provider.solvable_id("e", 1),
        // Does not obey the locked clause since it has not been requested
        // in a version set by another solvable
        provider.solvable_id("locked", 1),
        provider.solvable_id("unknown-deps", Pack::new(1).with_unknown_deps()),
    ];

    let mut solver = Solver::new(provider);

    let problem = Problem::new()
        .requirements(requirements)
        .constraints(constraints)
        .soft_requirements(extra_solvables);
    let solved = solver.solve(problem).unwrap();

    let result = transaction_to_string(solver.provider(), &solved);
    assert_snapshot!(result, @r###"
        a=1
        b=1
        c=1
        d=1
        e=1
        locked=1
        "###);
}

/// Test that a soft requirement which conflicts with the hard solution is
/// handled correctly when forbid clauses are created lazily.
///
/// Only a=1 matches the hard requirement. The soft requirement a=2 has a
/// circular dependency on "a", so encoding it registers both a=1 and a=2 as
/// forbid targets after both are already decided true. The solver should
/// detect the conflict and exclude a=2 from the solution.
#[test]
fn test_solve_with_soft_requirement_forbid_clause_conflict() {
    let mut provider = BundleBoxProvider::from_packages(&[("a", 1, vec![]), ("a", 2, vec!["a"])]);

    // Only a=1 matches the hard requirement, so a=2 is never a matching
    // candidate during the hard solve and no forbid clause is created.
    let requirements = provider.requirements(&["a 1..2"]);
    let extra_solvables = [provider.solvable_id("a", 2)];

    let mut solver = Solver::new(provider);
    let problem = Problem::new()
        .requirements(requirements)
        .soft_requirements(extra_solvables);
    let solved = solver.solve(problem).unwrap();

    let result = transaction_to_string(solver.provider(), &solved);
    assert_snapshot!(result, @r###"
    a=1
    "###);
}

/// A soft requirement is subject to the conditions on its package: `a 2`
/// fires `b 2; if a`, which has no candidates, so `a 2` cannot be installed.
#[test]
fn test_soft_requirement_fires_condition() {
    let mut provider =
        BundleBoxProvider::from_packages(&[("a", 1, vec![]), ("a", 2, vec![]), ("b", 1, vec![])]);
    let requirements = provider.requirements(&["b 2; if a"]);
    let extra_solvables = [provider.solvable_id("a", 2)];

    let mut solver = Solver::new(provider);
    let problem = Problem::new()
        .requirements(requirements)
        .soft_requirements(extra_solvables);
    let solved = solver.solve(problem).unwrap();

    let result = transaction_to_string(solver.provider(), &solved);
    assert_snapshot!(result, @"");
}

/// The soft requirement `s` needs `d`. `d 2` conflicts with the installed
/// `r 1` and `d 1` does not, so the conflict on `d 2` must not backjump below
/// `s` and drop it.
#[test]
fn test_soft_requirement_survives_backjump_below_its_level() {
    let mut provider = BundleBoxProvider::new();
    provider.add_package("r", 1.into(), &[], &[]);
    provider.add_package("s", 1.into(), &["d"], &[]);
    provider.add_package("d", 2.into(), &[], &["r 2..3"]);
    provider.add_package("d", 1.into(), &[], &[]);
    let requirements = provider.requirements(&["r"]);
    let extra_solvables = [provider.solvable_id("s", 1)];

    let mut solver = Solver::new(provider);
    let problem = Problem::new()
        .requirements(requirements)
        .soft_requirements(extra_solvables);
    let solved = solver.solve(problem).unwrap();

    let result = transaction_to_string(solver.provider(), &solved);
    assert_snapshot!(result, @r"
    d=1
    r=1
    s=1
    ");
}

/// Installing the soft requirement `c 2` fires `b 5..8; if b 0..3` of the
/// installed `a 2`, which is false under the hard solution. `c 2` cannot be
/// installed.
#[test]
fn test_soft_requirement_falsifying_earlier_solution() {
    let mut provider = BundleBoxProvider::new();
    provider.add_package("b", 1.into(), &[], &[]);
    provider.add_package("a", 3.into(), &["b"], &[]);
    provider.add_package("c", 2.into(), &["b"], &[]);
    provider.add_package("a", 2.into(), &["b 5..8; if b 0..3"], &[]);
    provider.add_package("b", 3.into(), &["c 5..6"], &[]);
    provider.exclude("a", 3, "it is externally excluded");
    provider.hint_dependencies_available = true;
    let requirements = provider.requirements(&["a"]);
    let extra_solvables = [provider.solvable_id("c", 2)];

    let mut solver = Solver::new(provider);
    let problem = Problem::new()
        .requirements(requirements)
        .soft_requirements(extra_solvables);
    let solved = solver.solve(problem).unwrap();

    let result = transaction_to_string(solver.provider(), &solved);
    assert_snapshot!(result, @r"
    a=2
    ");
}

/// A soft requirement on an excluded solvable whose package is first loaded
/// during the soft run is dropped.
#[test]
fn test_soft_requirement_on_excluded_solvable() {
    let mut provider =
        BundleBoxProvider::from_packages(&[("a", 1, vec!["b"]), ("b", 1, vec!["a"])]);
    provider.exclude("a", 1, "it is retracted");
    let extra_solvables = [provider.solvable_id("a", 1)];

    let mut solver = Solver::new(provider);
    let problem = Problem::new().soft_requirements(extra_solvables);
    let solved = solver.solve(problem).unwrap();

    let result = transaction_to_string(solver.provider(), &solved);
    assert_snapshot!(result, @"");
}

#[test]
fn test_solve_with_additional_with_constrains() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("a", 1, vec!["b 0..10"]),
        ("b", 1, vec![]),
        ("b", 2, vec![]),
        ("b", 3, vec![]),
        ("c", 1, vec![]),
        ("d", 1, vec!["f"]),
        ("e", 1, vec!["c"]),
    ]);

    provider.add_package("f", 1.into(), &[], &["c 2..3"]);
    provider.add_package("g", 1.into(), &[], &["b 2..3"]);
    provider.add_package("h", 1.into(), &[], &["b 1..2"]);
    provider.add_package("i", 1.into(), &[], &[]);
    provider.add_package("j", 1.into(), &["i"], &[]);
    provider.add_package("k", 1.into(), &["i"], &[]);
    provider.add_package("l", 1.into(), &["j", "k"], &[]);

    let requirements = provider.requirements(&["a 0..10", "e"]);
    let constraints = provider.version_sets(&["b 1..2", "c", "k 2..3"]);

    let extra_solvables = [
        provider.solvable_id("d", 1),
        provider.solvable_id("g", 1),
        provider.solvable_id("h", 1),
        provider.solvable_id("j", 1),
        provider.solvable_id("l", 1),
        provider.solvable_id("k", 1),
    ];

    let mut solver = Solver::new(provider);

    let problem = Problem::new()
        .requirements(requirements)
        .constraints(constraints)
        .soft_requirements(extra_solvables);

    let solved = solver.solve(problem).unwrap();

    let result = transaction_to_string(solver.provider(), &solved);
    assert_snapshot!(result, @r###"
        a=1
        b=1
        c=1
        e=1
        h=1
        i=1
        j=1
        "###);
}

#[test]
fn test_snapshot() {
    let provider = BundleBoxProvider::from_packages(&[
        ("menu", 15, vec!["dropdown 2..3"]),
        ("menu", 10, vec!["dropdown 1..2"]),
        ("dropdown", 2, vec!["icons 2"]),
        ("dropdown", 1, vec!["intl 3; if menu"]),
        ("icons", 2, vec![]),
        ("icons", 1, vec![]),
        ("intl", 5, vec![]),
        ("intl", 3, vec![]),
    ]);

    let menu_name_id = provider.package_name("menu");

    let snapshot = provider.into_snapshot();

    #[cfg(feature = "serde")]
    serialize_snapshot(&snapshot, "snapshot_pubgrub_menu.json");

    let mut snapshot_provider = snapshot.provider();
    let menu_req = snapshot_provider
        .add_package_requirement(menu_name_id, "*")
        .into();

    assert_snapshot!(solve_for_snapshot(snapshot_provider, &[menu_req], &[]));
}

/// The snapshot's *highest-index* version set must remain resolvable through a
/// [`resolvo::snapshot::SnapshotProvider`]. The provider used to route any
/// index `>= Mapping::max()` to the additional version sets added via
/// `add_package_requirement`, but `max()` is the highest inserted index (not a
/// count), so the snapshot's last version set was shadowed by the first
/// additional one, panicking with an out-of-bounds index when no additional
/// set existed, and silently resolving to the wrong version set otherwise.
#[test]
fn test_snapshot_highest_version_set_not_shadowed() {
    let provider = BundleBoxProvider::from_packages(&[("a", 1, vec!["b 1"]), ("b", 1, vec![])]);

    let a_name_id = provider.package_name("a");
    let snapshot = provider.into_snapshot();

    let mut snapshot_provider = snapshot.provider();
    let a_req = snapshot_provider
        .add_package_requirement(a_name_id, "*")
        .into();

    // Solving must resolve `b 1`, the highest-index version set in the
    // snapshot, to pull in `b`. With the shadowing bug the lookup either
    // panicked or resolved to the additional `a *` set, dropping `b`.
    assert_snapshot!(solve_for_snapshot(snapshot_provider, &[a_req], &[]), @r###"
    a=1
    b=1
    "###);
}

/// A snapshot that only covers some of the provider's packages has sparse
/// package ids. The candidates of every captured package must still be sorted
/// according to the original provider, not left in insertion order.
#[test]
fn test_snapshot_subset_of_packages_keeps_candidate_order() {
    let provider = BundleBoxProvider::from_packages(&[
        ("a", 1, vec![]),
        ("b", 1, vec![]),
        ("b", 2, vec![]),
        ("b", 3, vec![]),
    ]);

    let b_name_id = provider.package_name("b");
    let snapshot =
        resolvo::snapshot::DependencySnapshot::from_provider(provider, [b_name_id], [], [])
            .unwrap();

    let mut snapshot_provider = snapshot.provider();
    let b_req = snapshot_provider
        .add_package_requirement(b_name_id, "*")
        .into();

    // The original provider sorts the highest version first.
    assert_snapshot!(solve_for_snapshot(snapshot_provider, &[b_req], &[]), @"b=3");
}

#[test]
fn test_snapshot_union_requirements() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("icons", 2, vec![]),
        ("icons", 1, vec![]),
        ("intl", 5, vec![]),
        ("intl", 3, vec![]),
        ("union", 1, vec!["icons 2 | intl"]),
    ]);

    let requirements = provider.requirements(&["intl", "union"]);

    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]));
}

#[test]
fn test_union_empty_requirements() {
    let provider = BundleBoxProvider::from_packages(&[("a", 1, vec!["b 1 | c"]), ("b", 1, vec![])]);

    let result = solve_snapshot(provider, &["a"]);
    assert_snapshot!(result, @r"
    a=1
    b=1
    ");
}

#[test]
fn test_root_constraints() {
    let mut provider =
        BundleBoxProvider::from_packages(&[("icons", 1, vec![]), ("union", 1, vec!["icons"])]);

    let requirements = provider.requirements(&["union"]);
    let constraints = provider.version_sets(&["union 5"]);

    assert_snapshot!(solve_for_snapshot(provider, &requirements, &constraints));
}

#[test]
fn test_explicit_root_requirements() {
    let mut provider = BundleBoxProvider::from_packages(&[
        // `a` depends transitively on `b`
        ("a", 1, vec!["b"]),
        // `b` depends on `c`, but the highest version of `b` constrains `c` to `<2`.
        ("b", 1, vec!["c"]),
        ("b", 2, vec!["c 1..2"]),
        // `c` has more versions than `b`, so the heuristic will most likely pick `b` first.
        ("c", 1, vec![]),
        ("c", 2, vec![]),
        ("c", 3, vec![]),
        ("c", 4, vec![]),
        ("c", 5, vec![]),
    ]);

    // We require both `a` and `c` explicitly. The expected outcome will be that we
    // get the highest versions of `a` and `c` and a lower version of `b`.
    let requirements = provider.requirements(&["a", "c"]);

    let mut solver = Solver::new(provider);
    let problem = Problem::default().requirements(requirements);
    let solved = solver.solve(problem).unwrap();

    let result = transaction_to_string(solver.provider(), &solved);
    assert_snapshot!(result, @r###"
    a=1
    b=1
    c=5
    "###);
}

#[test]
fn test_conditional_requirements() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("foo", 1, vec!["baz; if bar"]),
        ("bar", 1, vec![]),
        ("baz", 1, vec![]),
    ]);

    let requirements = provider.requirements(&["foo", "bar"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @r###"
    bar=1
    baz=1
    foo=1
    "###);
}

#[test]
fn test_conditional_unsolvable() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("foo", 1, vec!["baz 2; if bar"]),
        ("bar", 1, vec![]),
        ("baz", 1, vec![]),
    ]);

    let requirements = provider.requirements(&["foo", "bar"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @"
    foo * cannot be installed because there are no viable options:
    └─ foo 1 would require
       └─ baz >=2, <3; if bar *, for which no candidates were found.
    The following packages are incompatible
    └─ bar * can be installed with any of the following options:
       └─ bar 1
    The conflict comes from these requested packages:
    └─ foo * conflicts with bar *
    ");
}

/// Every pair of requests is satisfiable; the conflict needs the condition's
/// trigger as well. A summary must not attribute it to just `a` and `b 2`.
#[test]
fn test_conditional_unsat_does_not_blame_satisfiable_subset() {
    let packages = [
        ("a", 1, vec!["b 1; if c"]),
        ("b", 1, vec![]),
        ("b", 2, vec![]),
        ("c", 1, vec![]),
    ];
    let error = solve_unsat(
        BundleBoxProvider::from_packages(&packages),
        &["a", "b 2", "c"],
    );
    assert_snapshot!(error, @"
    The following packages are incompatible because they require conflicting versions of b
    ├─ (A) b >=2, <3 can be installed with any of the following options:
    │  └─ b 2
    ├─ c * can be installed with any of the following options:
    │  └─ c 1
    └─ a * cannot be installed because there are no viable options:
       └─ a 1 would require
          └─ b >=1, <2; if c *, which cannot be installed because there are no viable options:
             └─ b 1, which conflicts with b >=2, <3 (A)
    The conflict comes from these requested packages:
    └─ a * conflicts with b >=2, <3 and c *
    ");

    assert_snapshot!(solve_snapshot(BundleBoxProvider::from_packages(&packages), &["a", "b 2"]), @r"
    a=1
    b=2
    ");
    assert_snapshot!(solve_snapshot(BundleBoxProvider::from_packages(&packages), &["a", "c"]), @r"
    a=1
    b=1
    c=1
    ");
    assert_snapshot!(solve_snapshot(BundleBoxProvider::from_packages(&packages), &["b 2", "c"]), @r"
    b=2
    c=1
    ");
}

/// The condition of `c 2; if e` is encoded with `e`'s at-least-one variable
/// while `p` adds a decision level above `e`. The conflict on `c 2` backjumps
/// below that level, which must not leave the requirement unenforced.
#[test]
fn test_conditional_unsolvable_after_backjump() {
    let packages = [
        ("e", 1, vec!["c 3..5"]),
        ("p", 1, vec![]),
        ("p", 2, vec![]),
        ("c", 3, vec![]),
        ("c", 2, vec![]),
    ];
    let mut provider = BundleBoxProvider::from_packages(&packages);

    let requirements = provider.requirements(&["c 2; if e", "p", "e"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @"
    The following packages are incompatible because they require conflicting versions of c
    ├─ (A) c >=2, <3; if e * can be installed with any of the following options:
    │  └─ c 2
    └─ e * cannot be installed because there are no viable options:
       └─ e 1 would require
          └─ c >=3, <5, which cannot be installed because there are no viable options:
             └─ c 3, which conflicts with c >=2, <3 (A)
    The conflict comes from these requested packages:
    └─ e * conflicts with c >=2, <3; if e *
    ");

    assert_snapshot!(solve_snapshot(BundleBoxProvider::from_packages(&packages), &["c 2; if e", "p"]), @"p=2");
    assert_snapshot!(solve_snapshot(BundleBoxProvider::from_packages(&packages), &["e"]), @r"
    c=3
    e=1
    ");
}

/// Merely requesting `c` does not activate `if c 1`: removing `d` lets the
/// solver choose `c 2`. The summary must retain the request that forces `c 1`.
#[test]
fn test_conditional_conflict_requires_matching_version() {
    let packages = [
        ("a", 1, vec!["b 1; if c 1"]),
        ("b", 1, vec![]),
        ("b", 2, vec![]),
        ("c", 1, vec![]),
        ("c", 2, vec![]),
        ("d", 1, vec!["c 1"]),
    ];
    assert_snapshot!(solve_unsat(BundleBoxProvider::from_packages(&packages), &["a", "b 2", "c", "d"]), @"
    The following packages are incompatible because they require conflicting versions of b
    ├─ (A) b >=2, <3 can be installed with any of the following options:
    │  └─ b 2
    ├─ d * can be installed with any of the following options:
    │  └─ d 1 would require
    │     └─ c >=1, <2, which can be installed with any of the following options:
    │        └─ c 1
    └─ a * cannot be installed because there are no viable options:
       └─ a 1 would require
          └─ b >=1, <2; if c >=1, <2, which cannot be installed because there are no viable options:
             └─ b 1, which conflicts with b >=2, <3 (A)
    The conflict comes from these requested packages:
    └─ a * conflicts with b >=2, <3 and d *
    ");
    assert_snapshot!(solve_snapshot(BundleBoxProvider::from_packages(&packages), &["a", "b 2", "c"]), @r"
    a=1
    b=2
    c=2
    ");
}

/// The conflict needs both `c` and one of the OR branches. Neither the
/// conjunct nor the selected disjunct may disappear during minimization.
#[test]
fn test_conditional_conflict_and_or() {
    let packages = [
        ("a", 1, vec!["b 1; if d or e and c"]),
        ("b", 1, vec![]),
        ("b", 2, vec![]),
        ("c", 1, vec![]),
        ("d", 1, vec![]),
        ("e", 1, vec![]),
    ];
    assert_snapshot!(solve_unsat(BundleBoxProvider::from_packages(&packages), &["a", "b 2", "c", "d", "e"]), @"
    The following packages are incompatible because they require conflicting versions of b
    ├─ (A) b >=2, <3 can be installed with any of the following options:
    │  └─ b 2
    ├─ c * can be installed with any of the following options:
    │  └─ c 1
    ├─ e * can be installed with any of the following options:
    │  └─ e 1
    └─ a * cannot be installed because there are no viable options:
       └─ a 1 would require
          └─ b >=1, <2; if ((d * or e *) and c *), which cannot be installed because there are no viable options:
             └─ b 1, which conflicts with b >=2, <3 (A)
    The conflict comes from these requested packages:
    └─ a * conflicts with b >=2, <3, c * and e *
    ");
    assert_snapshot!(solve_unsat(BundleBoxProvider::from_packages(&packages), &["a", "b 2", "c", "e"]), @"
    The following packages are incompatible because they require conflicting versions of b
    ├─ (A) b >=2, <3 can be installed with any of the following options:
    │  └─ b 2
    ├─ c * can be installed with any of the following options:
    │  └─ c 1
    ├─ e * can be installed with any of the following options:
    │  └─ e 1
    └─ a * cannot be installed because there are no viable options:
       └─ a 1 would require
          └─ b >=1, <2; if ((d * or e *) and c *), which cannot be installed because there are no viable options:
             └─ b 1, which conflicts with b >=2, <3 (A)
    The conflict comes from these requested packages:
    └─ a * conflicts with b >=2, <3, c * and e *
    ");
    assert_snapshot!(solve_snapshot(BundleBoxProvider::from_packages(&packages), &["a", "b 2", "d", "e"]), @r"
    a=1
    b=2
    d=1
    e=1
    ");
    assert_snapshot!(solve_snapshot(BundleBoxProvider::from_packages(&packages), &["a", "b 2", "c"]), @r"
    a=1
    b=2
    c=1
    ");
}

/// Alternatives with the same missing dependency but different conditions
/// must keep their conditions in both the tree and the conflict summary.
#[test]
fn test_conditional_conflict_keeps_alternative_conditions() {
    let provider = || {
        let mut provider = BundleBoxProvider::new();
        provider.add_package("a", Pack::new(1).with_build("x"), &["b; if c"], &[]);
        provider.add_package("a", Pack::new(1).with_build("y"), &["b; if d"], &[]);
        provider.add_package("c", Pack::new(1), &[], &[]);
        provider.add_package("d", Pack::new(1), &[], &[]);
        provider
    };
    assert_snapshot!(solve_unsat(provider(), &["a", "c", "d"]), @"
    a * cannot be installed because there are no viable options:
    ├─ a 1 x would require
    │  └─ b *; if c *, for which no candidates were found.
    └─ a 1 y would require
       └─ b *; if d *, for which no candidates were found.
    The following packages are incompatible
    ├─ c * can be installed with any of the following options:
    │  └─ c 1
    └─ d * can be installed with any of the following options:
       └─ d 1
    The conflict comes from these requested packages:
    └─ a * conflicts with c * and d *
    ");
    assert_snapshot!(solve_snapshot(provider(), &["a", "c"]), @"
    a=1
    c=1
    ");
    assert_snapshot!(solve_snapshot(provider(), &["a", "d"]), @"
    a=1
    d=1
    ");
}

#[test]
fn test_conditional_unsolvable_without_condition() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("foo", 1, vec![]),
        ("foo", 2, vec!["baz 2; if bar"]), /* This will not be selected because baz 2 conflicts
                                            * with the requirement. */
        ("bar", 1, vec![]),
        ("baz", 1, vec![]),
        ("baz", 2, vec![]),
    ]);

    let requirements = provider.requirements(&["foo", "bar", "baz 1"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @r###"
    bar=1
    baz=1
    foo=1
    "###);
}

#[test]
fn test_conditional_requirements_version_set() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("foo", 1, vec!["baz; if bar 1"]),
        ("bar", 1, vec![]),
        ("bar", 2, vec![]),
        ("baz", 1, vec![]),
    ]);

    let requirements = provider.requirements(&["foo", "bar"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @r###"
    bar=2
    foo=1
    "###);
}

/// A condition that fired on a rejected branch must not require either its
/// dependency or a non-matching version on the surviving branch.
#[test]
fn test_condition_not_enforced_after_backtracking() {
    for exclude_non_matching in [false, true] {
        for matching_versions in [1, 2] {
            let mut provider = BundleBoxProvider::from_packages(&[
                ("a", 1, vec!["b; if c 2..4"]),
                ("x", 2, vec!["c 2"]),
                ("x", 1, vec![]),
                ("c", 1, vec![]),
                ("c", 2, vec![]),
            ]);
            if matching_versions == 2 {
                provider.add_package("c", 3.into(), &[], &[]);
            }
            if exclude_non_matching {
                provider.exclude("c", 1, "it is retracted");
            }
            let requirements = provider.requirements(&["a", "x"]);
            insta::allow_duplicates! {
                assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @r"
                a=1
                x=1
                ");
            }
        }
    }
}

/// Backtracking away from a condition's trigger must disable the requirement,
/// even if every non-matching version of the trigger is locked out.
#[test]
fn test_conditional_requirement_disabled_after_backtracking() {
    let provider = || {
        let mut provider = BundleBoxProvider::from_packages(&[
            ("app", 1, vec![]),
            ("app", 2, vec!["dep 2"]),
            ("dep", 1, vec![]),
            ("dep", 2, vec![]),
            ("guard", 1, vec!["dep 1; if dep 2"]),
        ]);
        provider.set_locked("dep", 2);
        provider
    };
    assert_snapshot!(solve_snapshot(provider(), &["dep 1; if dep 2", "app"]), @"app=1");
    assert_snapshot!(solve_snapshot(provider(), &["guard", "app"]), @r"
    app=1
    guard=1
    ");
    assert_snapshot!(solve_unsat(provider(), &["dep 1; if dep 2", "app 2"]));
}

/// A non-matching version installed alongside a matching version cannot
/// disable a condition, including when all versions match.
#[test]
fn test_condition_on_multi_version_package_is_enforced() {
    let [partial, all] = ["b; if c 2", "b; if c"].map(|dependency| {
        let mut provider = BundleBoxProvider::from_packages(&[
            ("a", 1, vec![dependency]),
            ("c", 1, vec![]),
            ("c", 2, vec![]),
        ]);
        provider.set_allow_multiple("c");
        let requirements = provider.requirements(&["a", "c 1", "c 2"]);
        solve_for_snapshot(provider, &requirements, &[])
    });
    assert_snapshot!(partial, @r"
    a * cannot be installed because there are no viable options:
    └─ a 1 would require
       └─ b *; if c >=2, <3, for which no candidates were found.
    The following packages are incompatible
    └─ c >=2, <3 can be installed with any of the following options:
       └─ c 2
    The conflict comes from these requested packages:
    └─ a * conflicts with c >=2, <3
    ");
    assert_snapshot!(all, @r"
    a * cannot be installed because there are no viable options:
    └─ a 1 would require
       └─ b *; if c *, for which no candidates were found.
    The following packages are incompatible
    └─ c >=1, <2 can be installed with any of the following options:
       └─ c 1
    The conflict comes from these requested packages:
    └─ a * conflicts with c >=1, <2
    ");
}

/// Backtracking must re-derive a condition helper created after the matching
/// candidate was installed, even if that candidate survives the backtrack.
#[test]
fn test_condition_is_rederived_after_backtracking() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("e", 1, vec!["c 3..5"]),
        ("e", 2, vec![]),
        ("p", 1, vec![]),
        ("p", 2, vec![]),
        ("c", 3, vec![]),
        ("c", 2, vec![]),
    ]);
    let requirements = provider.requirements(&["c 2; if e", "p", "e 1"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]));
}

/// Both branches eventually install a matching version. Selecting the second
/// version must activate its conditions even if its dependencies were prefetched.
#[test]
fn test_condition_links_late_candidates() {
    for hint_dependencies_available in [false, true] {
        let mut provider = BundleBoxProvider::from_packages(&[
            ("a", 1, vec!["missing; if c 1..3", "b; if c 1..4"]),
            ("b", 1, vec![]),
            ("x", 2, vec!["c 1"]),
            ("x", 1, vec!["c 2"]),
            ("c", 1, vec![]),
            ("c", 2, vec![]),
            ("c", 3, vec![]),
        ]);
        provider.hint_dependencies_available = hint_dependencies_available;
        let requirements = provider.requirements(&["a", "x"]);
        insta::allow_duplicates! {
            assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]));
        }
    }
}

/// Soft candidates can become reachable after the hard solve has already
/// activated and then backtracked over conditions. Each candidate must still
/// activate every matching condition, and no non-matching conditions.
#[test]
fn test_condition_links_late_soft_candidates() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("a", 1, vec!["missing; if c 1..3", "b; if c 1..4"]),
        ("b", 1, vec![]),
        ("x", 2, vec!["c 1"]),
        ("x", 1, vec![]),
        ("c", 1, vec![]),
        ("c", 2, vec![]),
        ("c", 3, vec![]),
    ]);
    let requirements = provider.requirements(&["a", "x"]);
    let extra_solvables = [provider.solvable_id("c", 2), provider.solvable_id("c", 3)];
    let mut solver = Solver::new(provider);
    let problem = Problem::new()
        .requirements(requirements)
        .soft_requirements(extra_solvables);
    let solved = solver
        .solve(problem)
        .expect("the hard requirements are satisfiable");
    assert_snapshot!(transaction_to_string(solver.provider(), &solved), @r"
    a=1
    b=1
    c=3
    x=1
    ");
}

/// An explicitly requested soft solvable need not appear in the candidates
/// fetched by name. It must not activate a condition merely by sharing that name.
#[test]
fn test_condition_ignores_unlisted_soft_candidate() {
    for soft_candidate_first in [false, true] {
        let mut provider = BundleBoxProvider::from_packages(&[
            ("a", 1, vec!["missing; if c 1..3"]),
            ("x", 2, vec!["c 1"]),
            ("x", 1, vec![]),
            ("c", 1, vec![]),
            ("c", 2, vec![]),
        ]);
        let (requirements, extra_solvables) = if soft_candidate_first {
            (
                provider.requirements(&["a"]),
                vec![
                    provider.solvable_id("c", 3),
                    provider.solvable_id("x", 2),
                    provider.solvable_id("x", 1),
                    provider.solvable_id("c", 2),
                ],
            )
        } else {
            (
                provider.requirements(&["a", "x"]),
                vec![provider.solvable_id("c", 2), provider.solvable_id("c", 3)],
            )
        };
        let mut solver = Solver::new(provider);
        let problem = Problem::new()
            .requirements(requirements)
            .soft_requirements(extra_solvables);
        let solved = solver
            .solve(problem)
            .expect("the hard requirements are satisfiable");
        insta::allow_duplicates! {
            assert_snapshot!(transaction_to_string(solver.provider(), &solved), @r"
            a=1
            c=3
            x=1
            ");
        }
    }
}

/// A singleton condition on the requiring candidate is unconditional once
/// that candidate is installed, including when no dependency candidate exists.
#[test]
fn test_condition_on_requiring_candidate() {
    let mut provider = BundleBoxProvider::from_packages(&[("a", 1, vec!["b; if a"])]);
    let requirements = provider.requirements(&["a"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @r"
    a * cannot be installed because there are no viable options:
    └─ a 1 would require
       └─ b *, for which no candidates were found.
    ");
}

#[test]
fn test_conditional_and() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("foo", 1, vec!["icon; if bar and baz"]),
        ("bar", 1, vec![]),
        ("bar", 2, vec![]),
        ("baz", 1, vec![]),
        ("icon", 1, vec![]),
    ]);

    let requirements = provider.requirements(&["foo", "bar", "baz"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @r###"
    bar=2
    baz=1
    foo=1
    icon=1
    "###);
}

#[test]
fn test_conditional_and_mismatch() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("foo", 1, vec!["icon; if bar and baz"]),
        ("bar", 1, vec![]),
        ("baz", 1, vec![]),
        ("icon", 1, vec![]),
    ]);

    let requirements = provider.requirements(&["foo", "bar"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @r###"
    bar=1
    foo=1
    "###);
}

#[test]
fn test_conditional_or() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("foo", 1, vec!["icon; if bar or baz"]),
        ("bar", 1, vec![]),
        ("baz", 1, vec![]),
        ("icon", 1, vec![]),
    ]);

    let requirements = provider.requirements(&["foo", "bar"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @r###"
    bar=1
    foo=1
    icon=1
    "###);
}

#[test]
fn test_conditional_complex() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("foo", 1, vec!["icon; if bar and baz or menu"]),
        ("bar", 1, vec![]),
        ("baz", 1, vec![]),
        ("icon", 1, vec![]),
    ]);

    let requirements = provider.requirements(&["foo", "bar", "baz"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @r###"
    bar=1
    baz=1
    foo=1
    icon=1
    "###);
}

#[test]
#[traced_test]
fn test_condition_missing_requirement() {
    let mut provider =
        BundleBoxProvider::from_packages(&[("menu", 1, vec!["bla; if intl"]), ("intl", 1, vec![])]);

    let requirements = provider.requirements(&["menu"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @"menu=1");
}

// ---------------------------------------------------------------------------
// Lazy conditional candidate loading
// ---------------------------------------------------------------------------
//
// The tests below cover the edge cases of the lazy-conditional-candidates
// mechanism: deferred requirements should only fetch the gated packages once
// the condition actually fires, multi-disjunct conditions should fire
// per-disjunct, deferral must survive backtracking, etc.

/// The conditional requirement's "if C" gate never fires, so the gated package
/// `bla` (and its dependency `dep`) should never have its candidates fetched.
#[test]
#[traced_test]
fn test_lazy_conditional_skips_unreached_candidates() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("foo", 1, vec!["bla; if bar"]),
        ("bla", 1, vec!["dep"]),
        ("dep", 1, vec![]),
        ("bar", 1, vec![]),
    ]);

    // We do *not* require `bar`, so the condition `if bar` never fires.
    let requirements = provider.requirements(&["foo"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let result = transaction_to_string(solver.provider(), &solved);
    assert_snapshot!(result, @"foo=1");

    let fetched = solver.provider().requested_package_names();
    assert!(
        !fetched.iter().any(|name| name == "bla"),
        "expected `bla` to remain unfetched, got {fetched:?}"
    );
    assert!(
        !fetched.iter().any(|name| name == "dep"),
        "expected `dep` to remain unfetched, got {fetched:?}"
    );
}

/// When the condition fires the deferred clause is encoded and the gated
/// package is fetched. Sanity check that the eager observable behaviour still
/// produces the right solution.
#[test]
#[traced_test]
fn test_lazy_conditional_fires_when_condition_holds() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("foo", 1, vec!["bla; if bar"]),
        ("bla", 1, vec![]),
        ("bar", 1, vec![]),
    ]);

    let requirements = provider.requirements(&["foo", "bar"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @r###"
    bar=1
    bla=1
    foo=1
    "###);
}

/// `a OR b` is a multi-disjunct condition. Firing only `a` should still
/// produce a correct solution: the `a`-disjunct's clause is encoded when `a`
/// is selected, and the `b`-disjunct stays deferred (and is never needed).
#[test]
#[traced_test]
fn test_lazy_conditional_multi_disjunct_fires_per_disjunct() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("foo", 1, vec!["bla; if a or b"]),
        ("bla", 1, vec![]),
        ("a", 1, vec![]),
        ("b", 1, vec![]),
    ]);

    // Only require `a`, not `b`. The disjunct gated on `a` must fire so that
    // `bla` is included.
    let requirements = provider.requirements(&["foo", "a"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @r###"
    a=1
    bla=1
    foo=1
    "###);
}

/// Multiple `requires ... if C` for the same condition should all be encoded
/// when `C` fires. This exercises the "Multiple conditional requirements share
/// the same `ConditionId`" edge case.
#[test]
#[traced_test]
fn test_lazy_conditional_shared_condition_fires_all() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("foo", 1, vec!["bla; if cond", "ext; if cond"]),
        ("bla", 1, vec![]),
        ("ext", 1, vec![]),
        ("cond", 1, vec![]),
    ]);

    let requirements = provider.requirements(&["foo", "cond"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @r###"
    bla=1
    cond=1
    ext=1
    foo=1
    "###);
}

/// When the condition fires *and* the requirement is unsolvable, the solver
/// must report the conflict, not panic and not loop forever.
#[test]
#[traced_test]
fn test_lazy_conditional_late_arriving_conflict_is_reported() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("foo", 1, vec!["bla 2; if bar"]),
        ("bar", 1, vec![]),
        ("bla", 1, vec![]),
    ]);

    // The condition `if bar` will fire because we require `bar`; the gated
    // requirement asks for `bla 2` but only `bla 1` exists, so the resolution
    // is unsolvable.
    let requirements = provider.requirements(&["foo", "bar"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @"
    foo * cannot be installed because there are no viable options:
    └─ foo 1 would require
       └─ bla >=2, <3; if bar *, for which no candidates were found.
    The following packages are incompatible
    └─ bar * can be installed with any of the following options:
       └─ bar 1
    The conflict comes from these requested packages:
    └─ foo * conflicts with bar *
    ");
}

/// Force backtracking through a deferred conditional requirement: `b 1` forces
/// `cond`, which fires the deferred `bla; if cond`. Then the solver finds a
/// conflict on `bla 2` and must backtrack. After backtracking it picks `b 2`
/// (which does not force `cond`), and the deferred clause is *already*
/// encoded (clauses are not unlearnt). The solver must still find a solution
/// and must not encode the deferred clause twice.
#[test]
#[traced_test]
fn test_lazy_conditional_survives_backtracking() {
    // Force the solver down a path that fires the deferred condition and
    // then backtracks:
    //
    // - root requires `foo` and `cond`. `cond` is required unconditionally
    //   so the condition `if cond` is guaranteed to fire.
    // - `foo` has two versions; the higher (`foo=2`) carries `bla 2`
    //   (no candidate -> conflict) in addition to the deferred `bla; if
    //   cond`. The conflict is only discovered after the deferred clause
    //   fires and forces a `bla` selection.
    // - After backtracking the solver settles on `foo=1`, which only has
    //   the deferred `bla; if cond` requirement. The deferred clause is
    //   reused from the failed branch (CDCL does not unlearn clauses).
    let mut provider = BundleBoxProvider::from_packages(&[
        ("foo", 2, vec!["bla; if cond", "bla 2"]),
        ("foo", 1, vec!["bla; if cond"]),
        ("bla", 1, vec![]),
        ("cond", 1, vec![]),
    ]);

    let requirements = provider.requirements(&["foo", "cond"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let result = transaction_to_string(solver.provider(), &solved);
    assert_snapshot!(result, @r###"
    bla=1
    cond=1
    foo=1
    "###);

    // The `if cond` disjunct fired (cond is required), so the deferred
    // entry was drained. The map must be empty even though the solve went
    // through a conflict + backtrack on `foo=2`. A future regression that
    // accidentally re-enqueues an entry on backtrack would leave a
    // leftover here -- this is the observable hook for the "remove on
    // first fire" invariant.
    assert_eq!(
        solver.deferred_requirements_count(),
        0,
        "deferred entries must be drained on first fire and never re-added"
    );

    // Resolve the exact same problem on a fresh solver and record its
    // clause count. The lazy path is deterministic, so a re-solve from
    // scratch produces the same clauses. If the original solve's
    // backtracking accidentally caused a double-encode of any deferred
    // clause, its clause count would be higher than the fresh re-solve's.
    let fresh_clauses = {
        let mut provider = BundleBoxProvider::from_packages(&[
            ("foo", 2, vec!["bla; if cond", "bla 2"]),
            ("foo", 1, vec!["bla; if cond"]),
            ("bla", 1, vec![]),
            ("cond", 1, vec![]),
        ]);
        let requirements = provider.requirements(&["foo", "cond"]);
        let mut fresh_solver = Solver::new(provider);
        let problem = Problem::new().requirements(requirements);
        let _ = fresh_solver.solve(problem).unwrap();
        fresh_solver.clause_count()
    };
    assert_eq!(
        solver.clause_count(),
        fresh_clauses,
        "clause count must match a fresh re-solve; a mismatch would mean a \
         deferred entry was encoded more than once"
    );
}

/// Regression test for the lazy-conditional prefetch path: a candidate of a
/// deferred requirement can already be decided *false* by the time the
/// condition fires. `c`'s constraint `gated 2..3` propagates `gated=1` to
/// false as soon as `c` is installed. When `cond` is later installed, the
/// deferred `gated; if cond` fires and the encoder loads the `gated`
/// candidates, prefetching their dependencies (the provider hints that they
/// are cheaply available). Encoding `gated=1`'s requires/constrains clauses
/// while `gated=1` is false used to trip the
/// `assert_ne!(.., Some(false))` in `WatchedLiterals::constrains` (pairwise
/// encoding) and `WatchedLiterals::constrains_parent` (shared encoding). The
/// clauses must be added rather than skipped: the false assignment can be
/// backtracked later, and neither the drained deferred entry nor the
/// prefetched solvable is ever revisited.
#[test]
#[traced_test]
fn test_lazy_conditional_prefetches_forbidden_candidate() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("a", 1, vec!["gated; if cond"]),
        ("trigger", 1, vec!["cond"]),
        ("cond", 1, vec![]),
        ("gated", 2, vec![]),
        ("dep", 1, vec![]),
        ("z", 1, vec![]),
        ("w", 1, vec![]),
        ("w", 2, vec![]),
        ("w", 3, vec![]),
        ("w", 4, vec![]),
    ]);
    provider.hint_dependencies_available = true;
    // Installing `c` forbids `gated=1` through a constraint.
    provider.add_package("c", 1.into(), &[], &["gated 2..3"]);
    // `gated=1` carries a requirement and two constraints so that the
    // requires path and both constrains encodings run with a false parent:
    // `z 2..3` excludes a single candidate (pairwise `Constrains`), while
    // `w 5..6` excludes four candidates (shared `ConstrainsParent` encoding).
    provider.add_package("gated", 1.into(), &["dep"], &["z 2..3", "w 5..6"]);

    let requirements = provider.requirements(&["c", "a", "trigger"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let result = transaction_to_string(solver.provider(), &solved);
    assert_snapshot!(result, @r###"
    a=1
    c=1
    cond=1
    gated=2
    trigger=1
    "###);
}

/// `condition: None` requirements must continue to behave eagerly: the gated
/// package should be fetched even though we never decide on it. This is the
/// existing behaviour, kept here as a regression guard.
#[test]
#[traced_test]
fn test_lazy_conditional_unconditional_unaffected() {
    let mut provider =
        BundleBoxProvider::from_packages(&[("foo", 1, vec!["bla"]), ("bla", 1, vec![])]);

    let requirements = provider.requirements(&["foo"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let result = transaction_to_string(solver.provider(), &solved);
    assert_snapshot!(result, @r###"
    bla=1
    foo=1
    "###);

    let fetched = solver.provider().requested_package_names();
    assert!(
        fetched.iter().any(|name| name == "bla"),
        "unconditional requirements must still fetch their candidates; got {fetched:?}"
    );
}

/// A condition matching every candidate holds whenever any version of its
/// package is installed, but must not install the package itself.
#[test]
#[traced_test]
fn test_lazy_conditional_empty_complement_fires() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("foo", 1, vec!["bla; if bar"]),
        // Multiple versions of bar: the VS `bar *` still matches all of
        // them, so its complement is empty.
        ("bar", 1, vec![]),
        ("bar", 2, vec![]),
        ("bla", 1, vec![]),
    ]);

    // With `bar` requested, the condition fires and the deferred clause is
    // encoded.
    let requirements = provider.requirements(&["foo", "bar"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @r###"
    bar=2
    bla=1
    foo=1
    "###);
}

/// Determinism: running the same problem ten times must produce the exact
/// same solution. The deferred-requirement drain order must not depend on
/// hash iteration.
#[test]
fn test_lazy_conditional_determinism() {
    fn build_provider() -> BundleBoxProvider {
        BundleBoxProvider::from_packages(&[
            ("foo", 1, vec!["bla; if a", "ext; if b"]),
            ("foo", 2, vec!["bla; if a", "ext; if b"]),
            ("bla", 1, vec![]),
            ("ext", 1, vec![]),
            ("a", 1, vec![]),
            ("b", 1, vec![]),
        ])
    }

    let baseline = {
        let mut provider = build_provider();
        let requirements = provider.requirements(&["foo", "a", "b"]);
        let mut solver = Solver::new(provider);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).unwrap();
        transaction_to_string(solver.provider(), &solved)
    };

    for _ in 0..9 {
        let mut provider = build_provider();
        let requirements = provider.requirements(&["foo", "a", "b"]);
        let mut solver = Solver::new(provider);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).unwrap();
        let result = transaction_to_string(solver.provider(), &solved);
        assert_eq!(result, baseline, "non-deterministic solve");
    }
}

/// Multi-conjunct (`a AND b`) condition. `convert_conditions_to_dnf`
/// distributes AND over OR, so `cond_a AND cond_b` becomes a single disjunct
/// with two conjuncts. The lazy path's `condition_disjunct_holds` only fires
/// when *every* conjunct in the disjunct holds.
///
/// Existing tests cover only single-conjunct disjuncts (`if x` or `if x or
/// y`), leaving the `disjunct.iter().all(...)` arm of
/// `condition_disjunct_holds` unexercised. This test fixes that gap with
/// three sub-cases sharing the same fixture but with different root
/// requirements.
mod test_lazy_conditional_multi_conjunct_requires_all {
    use super::*;

    fn build_provider() -> BundleBoxProvider {
        BundleBoxProvider::from_packages(&[
            ("a", 1, vec!["b; if cond_a and cond_b"]),
            ("b", 1, vec![]),
            ("cond_a", 1, vec![]),
            ("cond_b", 1, vec![]),
        ])
    }

    /// Neither conjunct fires. `b` must not be in the resolution and must
    /// not have its candidates fetched.
    #[test]
    #[traced_test]
    fn neither_selected() {
        let mut provider = build_provider();
        let requirements = provider.requirements(&["a"]);
        let mut solver = Solver::new(provider);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).unwrap();
        let result = transaction_to_string(solver.provider(), &solved);
        assert_snapshot!(result, @"a=1");

        let fetched = solver.provider().requested_package_names();
        assert!(
            !fetched.iter().any(|n| n == "b"),
            "expected `b` to remain unfetched when neither conjunct holds, \
             got {fetched:?}"
        );
        assert_eq!(
            solver.deferred_requirements_count(),
            1,
            "the AND-disjunct never held, its deferred entry must remain"
        );
    }

    /// Only the first conjunct fires. `b` must not be in the resolution and
    /// must not have its candidates fetched: the lazy path requires *every*
    /// conjunct of the AND-disjunct to hold.
    #[test]
    #[traced_test]
    fn only_first_selected() {
        let mut provider = build_provider();
        let requirements = provider.requirements(&["a", "cond_a"]);
        let mut solver = Solver::new(provider);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).unwrap();
        let result = transaction_to_string(solver.provider(), &solved);
        assert_snapshot!(result, @r###"
        a=1
        cond_a=1
        "###);

        let fetched = solver.provider().requested_package_names();
        assert!(
            !fetched.iter().any(|n| n == "b"),
            "expected `b` to remain unfetched when only one conjunct holds, \
             got {fetched:?}"
        );
        assert_eq!(
            solver.deferred_requirements_count(),
            1,
            "second conjunct (cond_b) did not hold, deferred entry must remain"
        );
    }

    /// Both conjuncts fire. `b` must be in the resolution.
    #[test]
    #[traced_test]
    fn both_selected() {
        let mut provider = build_provider();
        let requirements = provider.requirements(&["a", "cond_a", "cond_b"]);
        let mut solver = Solver::new(provider);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).unwrap();
        let result = transaction_to_string(solver.provider(), &solved);
        assert_snapshot!(result, @r###"
        a=1
        b=1
        cond_a=1
        cond_b=1
        "###);

        assert_eq!(
            solver.deferred_requirements_count(),
            0,
            "both conjuncts hold, the deferred entry must have been drained"
        );
    }
}

/// Determinism under non-deterministic async ordering. The plain
/// [`test_lazy_conditional_determinism`] uses the default
/// `sleep_before_return = false`, so every `get_candidates` future resolves
/// synchronously and ordering is trivially deterministic. This test enables
/// `sleep_before_return = true` so each provider call awaits a 10 ms timer
/// inside the tokio runtime, forcing the `FuturesUnordered` driving the
/// encoder to actually interleave futures.
///
/// We then assert that across 10 runs of the same problem:
/// - the resolution (the solvables list) is byte-identical, and
/// - the sorted set of packages whose candidates were fetched
///   (`requested_package_names`) is byte-identical.
///
/// The second assertion is the load-bearing one for this test: it guards the
/// deferred-requirement drain order. A regression that drains
/// `SolverState::deferred_requirements` by hash iteration would still yield
/// the same final resolution (CDCL is deterministic given the same input
/// clauses) but the *order* in which conditional packages get fetched would
/// drift, observable here as differing `requested_package_names`.
#[test]
fn test_lazy_conditional_determinism_async() {
    fn build_provider() -> BundleBoxProvider {
        let mut p = BundleBoxProvider::from_packages(&[
            // Multiple deferred conditional requirements sharing distinct
            // conditions, plus an inner conditional on `bla` that only
            // fires once `a` is selected. The graph is non-trivial enough
            // that a buggy drain order would surface.
            ("foo", 1, vec!["bla; if a", "ext; if b", "tail; if c"]),
            ("foo", 2, vec!["bla; if a", "ext; if b", "tail; if c"]),
            ("bla", 1, vec!["inner; if a"]),
            ("ext", 1, vec![]),
            ("tail", 1, vec![]),
            ("inner", 1, vec![]),
            ("a", 1, vec![]),
            ("b", 1, vec![]),
            ("c", 1, vec![]),
        ]);
        // Force every provider future to await a real timer so the encoder's
        // `FuturesUnordered` driver actually has to interleave them.
        p.sleep_before_return = true;
        p
    }

    fn run() -> (String, Vec<String>) {
        let runtime = tokio::runtime::Builder::new_current_thread()
            .enable_time()
            .build()
            .unwrap();
        let mut provider = build_provider();
        let requirements = provider.requirements(&["foo", "a", "b", "c"]);
        let mut solver = Solver::new(provider).with_runtime(runtime);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).unwrap();
        let result = transaction_to_string(solver.provider(), &solved);
        let mut fetched = solver.provider().requested_package_names();
        // Sort so the assertion targets the *set* of fetched packages,
        // which is what determinism guarantees -- the *insertion* order
        // into the underlying HashSet is hash-randomised and not part of
        // the solver's contract.
        fetched.sort();
        (result, fetched)
    }

    let baseline = run();
    for i in 0..9 {
        let next = run();
        assert_eq!(
            next.0, baseline.0,
            "non-deterministic resolution under async ordering at iteration {i}"
        );
        assert_eq!(
            next.1, baseline.1,
            "non-deterministic fetched-packages set under async ordering at \
             iteration {i}"
        );
    }
}

/// Excluding a non-matching candidate does not select a matching candidate:
/// the condition stays inactive and its requirement remains deferred.
#[test]
#[traced_test]
fn test_lazy_conditional_externally_excluded_complement_does_not_fire() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("a", 1, vec!["b; if cond 2..3"]),
        ("b", 1, vec![]),
        ("cond", 1, vec![]),
        ("cond", 2, vec![]),
    ]);
    // Externally reject the *complement* candidate `cond=1`. Nothing forces
    // `cond=2` to be selected; the only requirement is on `a`.
    provider.exclude("cond", 1, "it is externally excluded");

    let requirements = provider.requirements(&["a"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let result = transaction_to_string(solver.provider(), &solved);

    // No matching candidate is installed, so `b` is not required.
    assert_snapshot!(result, @"a=1");

    // The deferred entry must still be sitting in the map (its disjunct
    // never held), confirming the lazy path's predicate is what kept `b`
    // out -- not some unrelated reason like `a` being uninstallable.
    assert_eq!(
        solver.deferred_requirements_count(),
        1,
        "the `if cond 2..3` disjunct never fired, so its deferred entry \
         must remain"
    );
}

#[cfg(feature = "serde")]
fn serialize_snapshot(
    snapshot: &resolvo::snapshot::DependencySnapshot,
    destination: impl AsRef<std::path::Path>,
) {
    let file = std::io::BufWriter::new(std::fs::File::create(destination.as_ref()).unwrap());
    serde_json::to_writer_pretty(file, snapshot).unwrap()
}

fn solve_for_snapshot<D: DependencyProvider<NameId = resolvo::NameId, SolvableId = SolvableId>>(
    provider: D,
    root_reqs: &[ConditionalRequirement],
    root_constraints: &[VersionSetId],
) -> String {
    let mut solver = Solver::new(provider);
    let problem = Problem::new()
        .requirements(root_reqs.to_vec())
        .constraints(root_constraints.to_vec());
    match solver.solve(problem) {
        Ok(solvables) => transaction_to_string(solver.provider(), &solvables),
        Err(UnsolvableOrCancelled::Unsolvable(conflict)) => {
            // Write the conflict graphviz to stderr
            let graph = conflict.graph(&solver);
            let mut output = stderr();
            writeln!(output, "UNSOLVABLE:").unwrap();
            graph
                .graphviz(&mut output, solver.provider(), true)
                .unwrap();
            writeln!(output, "\n").unwrap();

            // Format a user friendly error message
            conflict.display_user_friendly(&solver).to_string()
        }
        Err(UnsolvableOrCancelled::Cancelled(reason)) => *reason.downcast().unwrap(),
    }
}

// ============================================================================
// Constraint edge case tests
// ============================================================================
// These tests comprehensively cover the behavior of Constrains clauses
// (i.e. "if A is installed, B must NOT be installed") in both directions
// and various edge cases involving backtracking.

/// Forward direction: parent is installed, its constraint forbids certain versions
/// of another package. The solver should pick a compatible version.
/// Constraint spec "b 3..100" means b must be in [3,100). Versions outside that range are forbidden.
#[test]
fn test_constrains_forward_basic() {
    let mut provider = BundleBoxProvider::new();
    // a requires b and constrains b to >= 3 (forbids b=1, b=2)
    provider.add_package("a", 1.into(), &["b"], &["b 3..100"]);
    provider.add_package("b", 1.into(), &[], &[]);
    provider.add_package("b", 2.into(), &[], &[]);
    provider.add_package("b", 3.into(), &[], &[]);
    provider.add_package("b", 4.into(), &[], &[]);

    let requirements = provider.requirements(&["a"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let result = transaction_to_string(solver.provider(), &solved);
    // b=4 is the highest version in the allowed range [3,100)
    assert_snapshot!(result, @r###"
    a=1
    b=4
    "###);
}

/// Forward direction: parent constrains away ALL versions of a dependency
/// by specifying an empty allowed range.
#[test]
fn test_constrains_forward_all_forbidden() {
    let mut provider = BundleBoxProvider::new();
    // a requires b but its constraint of [100,200) excludes every available version
    provider.add_package("a", 1.into(), &["b"], &["b 100..200"]);
    provider.add_package("b", 1.into(), &[], &[]);
    provider.add_package("b", 2.into(), &[], &[]);

    let error = solve_unsat(provider, &["a"]);
    assert_snapshot!(error);
}

/// Reverse direction: b=2 is forced by `x`, then `a=3` which constrains b
/// to >= 3 can't be used (b=2 is outside [3,100)), so solver falls back to `a=2`.
#[test]
fn test_constrains_reverse_direction() {
    let mut provider = BundleBoxProvider::new();
    provider.add_package("x", 1.into(), &["b 2..3"], &[]);
    provider.add_package("b", 1.into(), &[], &[]);
    provider.add_package("b", 2.into(), &[], &[]);
    provider.add_package("b", 3.into(), &[], &[]);
    provider.add_package("a", 2.into(), &[], &[]);
    // a=3 constrains b to [3,100), so b=1 and b=2 are forbidden
    provider.add_package("a", 3.into(), &[], &["b 3..100"]);

    let requirements = provider.requirements(&["x", "a"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let result = transaction_to_string(solver.provider(), &solved);
    // b=2 forced by x, a=3 incompatible, falls back to a=2
    assert_snapshot!(result, @r###"
    a=2
    b=2
    x=1
    "###);
}

/// Reverse direction unsolvable: forced version conflicts with only parent version.
#[test]
fn test_constrains_reverse_unsat() {
    let mut provider = BundleBoxProvider::new();
    // x forces b=1
    provider.add_package("x", 1.into(), &["b 1..2"], &[]);
    provider.add_package("b", 1.into(), &[], &[]);
    provider.add_package("b", 2.into(), &[], &[]);
    // a constrains b to [2,100), so b=1 is forbidden
    provider.add_package("a", 1.into(), &[], &["b 2..100"]);

    let error = solve_unsat(provider, &["x", "a"]);
    assert_snapshot!(error);
}

/// Constraint with no version of constrained package selected.
/// The constraint should have no effect since the package isn't needed.
#[test]
fn test_constrains_no_version_selected() {
    let mut provider = BundleBoxProvider::new();
    // a constrains b to [100,200), forbidding all existing b versions
    // but nothing requires b, so constraint is irrelevant
    provider.add_package("a", 1.into(), &[], &["b 100..200"]);
    provider.add_package("b", 1.into(), &[], &[]);
    provider.add_package("b", 2.into(), &[], &[]);

    let requirements = provider.requirements(&["a"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let result = transaction_to_string(solver.provider(), &solved);
    assert_snapshot!(result, @r###"
    a=1
    "###);
}

/// Matching version selected: the constraint allows the selected version.
#[test]
fn test_constrains_matching_version_ok() {
    let mut provider = BundleBoxProvider::new();
    provider.add_package("x", 1.into(), &["b"], &[]);
    provider.add_package("b", 1.into(), &[], &[]);
    provider.add_package("b", 2.into(), &[], &[]);
    provider.add_package("b", 3.into(), &[], &[]);
    // a constrains b to [0,2), allowing b=1 and forbidding b=2 and b=3
    provider.add_package("a", 1.into(), &[], &["b 0..2"]);

    let requirements = provider.requirements(&["x", "a"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let result = transaction_to_string(solver.provider(), &solved);
    // b=1 is the only version in the allowed range
    assert_snapshot!(result, @r###"
    a=1
    b=1
    x=1
    "###);
}

/// Backtracking through constraints: solver tries b=3 first, backtracks to b=1.
#[test]
fn test_constrains_backtracking() {
    let mut provider = BundleBoxProvider::new();
    provider.add_package("a", 1.into(), &["b"], &[]);
    provider.add_package("b", 1.into(), &[], &[]);
    provider.add_package("b", 2.into(), &[], &[]);
    provider.add_package("b", 3.into(), &[], &[]);
    // c constrains b to [0,2), allowing b=1 and forbidding b=2 and b=3
    provider.add_package("c", 1.into(), &[], &["b 0..2"]);

    let requirements = provider.requirements(&["a", "c"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let result = transaction_to_string(solver.provider(), &solved);
    assert_snapshot!(result, @r###"
    a=1
    b=1
    c=1
    "###);
}

/// Diamond dependency with constraints on both sides.
#[test]
fn test_constrains_diamond() {
    let mut provider = BundleBoxProvider::new();
    // a requires c and constrains c to [3,100), forbidding c=1 and c=2
    provider.add_package("a", 1.into(), &["c"], &["c 3..100"]);
    // b requires c and constrains c to [0,5), forbidding c=5
    provider.add_package("b", 1.into(), &["c"], &["c 0..5"]);
    provider.add_package("c", 1.into(), &[], &[]);
    provider.add_package("c", 2.into(), &[], &[]);
    provider.add_package("c", 3.into(), &[], &[]);
    provider.add_package("c", 4.into(), &[], &[]);
    provider.add_package("c", 5.into(), &[], &[]);

    let requirements = provider.requirements(&["a", "b"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let result = transaction_to_string(solver.provider(), &solved);
    // c must be in [3,5) -> c=3 or c=4, highest wins
    assert_snapshot!(result, @r###"
    a=1
    b=1
    c=4
    "###);
}

/// Stress test: many versions with constraints.
#[test]
fn test_constrains_many_versions() {
    let mut provider = BundleBoxProvider::new();
    for v in 1..=50u32 {
        provider.add_package("big", v.into(), &[], &[]);
    }
    // a requires big and constrains it to [46,100), allowing 46-50 and forbidding 1-45
    provider.add_package("a", 1.into(), &["big"], &["big 46..100"]);

    let requirements = provider.requirements(&["a"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let result = transaction_to_string(solver.provider(), &solved);
    assert_snapshot!(result, @r###"
    a=1
    big=50
    "###);
}

/// Transitive constraint: a constrains b, which transitively affects c.
#[test]
fn test_constrains_transitive() {
    let mut provider = BundleBoxProvider::new();
    provider.add_package("b", 1.into(), &["c 1..2"], &[]);
    provider.add_package("b", 2.into(), &["c 2..3"], &[]);
    provider.add_package("c", 1.into(), &[], &[]);
    provider.add_package("c", 2.into(), &[], &[]);
    provider.add_package("x", 1.into(), &["b"], &[]);
    // a constrains b to [2,100), so b=1 is forbidden
    provider.add_package("a", 1.into(), &[], &["b 2..100"]);

    let requirements = provider.requirements(&["x", "a"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let result = transaction_to_string(solver.provider(), &solved);
    // a forbids b=1, so b=2 is selected, which requires c=2
    assert_snapshot!(result, @r###"
    a=1
    b=2
    c=2
    x=1
    "###);
}

/// The shared auxiliary-variable encoding emits the excluded candidates of a
/// constraint only once: N parents sharing a constraint over a package with M
/// excluded candidates produce M + N constrains clauses instead of N * M.
#[test]
fn test_constrains_shared_encoding_clause_count() {
    let solve_and_count = |parents: usize| {
        let mut provider = BundleBoxProvider::new();
        // All 10 versions of pkg are excluded, enough for the shared encoding.
        for v in 1..=10u32 {
            provider.add_package("pkg", v.into(), &[], &[]);
        }
        let parent_names = (0..parents).map(|i| format!("p{i}")).collect::<Vec<_>>();
        for name in &parent_names {
            provider.add_package(name, 1.into(), &[], &["pkg 11..100"]);
        }
        let requirements =
            provider.requirements(&parent_names.iter().map(String::as_str).collect::<Vec<_>>());
        let mut solver = Solver::new(provider);
        let problem = Problem::new().requirements(requirements);
        solver
            .solve(problem)
            .expect("nothing requires pkg, so the constraints are never violated");
        solver.clause_count()
    };

    // Each additional parent adds one requires clause and one parent clause;
    // the 10 excluded-candidate clauses are emitted only once.
    let single_parent = solve_and_count(1);
    let many_parents = solve_and_count(5);
    assert_eq!(many_parents - single_parent, 4 * 2);
}

/// Constraints that exclude only a few candidates keep the direct pairwise
/// encoding: every parent emits one clause per excluded candidate.
#[test]
fn test_constrains_pairwise_encoding_clause_count() {
    let solve_and_count = |parents: usize| {
        let mut provider = BundleBoxProvider::new();
        // Only 2 versions of pkg are excluded, too few for the shared encoding.
        provider.add_package("pkg", 1.into(), &[], &[]);
        provider.add_package("pkg", 2.into(), &[], &[]);
        let parent_names = (0..parents).map(|i| format!("p{i}")).collect::<Vec<_>>();
        for name in &parent_names {
            provider.add_package(name, 1.into(), &[], &["pkg 11..100"]);
        }
        let requirements =
            provider.requirements(&parent_names.iter().map(String::as_str).collect::<Vec<_>>());
        let mut solver = Solver::new(provider);
        let problem = Problem::new().requirements(requirements);
        solver
            .solve(problem)
            .expect("nothing requires pkg, so the constraints are never violated");
        solver.clause_count()
    };

    // Each additional parent adds one requires clause and one pairwise clause
    // per excluded candidate.
    let single_parent = solve_and_count(1);
    let many_parents = solve_and_count(5);
    assert_eq!(many_parents - single_parent, 4 * 3);
}

/// Like `test_unsat_constrains`, but with enough excluded candidates for the
/// constraint to use the shared auxiliary-variable encoding. The rendered
/// conflict must look exactly as if the constraint was encoded pairwise.
#[test]
fn test_unsat_constrains_shared_encoding() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("a", 10, vec!["b 50..100"]),
        ("b", 55, vec![]),
        ("b", 54, vec![]),
        ("b", 53, vec![]),
        ("b", 52, vec![]),
        ("b", 51, vec![]),
        ("b", 50, vec![]),
        ("b", 42, vec![]),
    ]);

    provider.add_package("c", 10.into(), &[], &["b 0..50"]);
    let error = solve_unsat(provider, &["a", "c"]);
    insta::assert_snapshot!(error);
}

/// Reverse direction through the shared encoding: an installed candidate that
/// is excluded by the constraint forbids the constraint's parent.
#[test]
fn test_unsat_constrains_shared_encoding_reverse() {
    // x forces b=1, while a constrains b to [5,100) which excludes b=1..4.
    let mut provider = BundleBoxProvider::from_packages(&[
        ("x", 1, vec!["b 1..2"]),
        ("b", 1, vec![]),
        ("b", 2, vec![]),
        ("b", 3, vec![]),
        ("b", 4, vec![]),
    ]);
    provider.add_package("a", 1.into(), &[], &["b 5..100"]);
    let error = solve_unsat(provider, &["x", "a"]);
    insta::assert_snapshot!(error);
}

/// Multiple parents sharing the same constraint through the shared encoding.
#[test]
fn test_unsat_constrains_shared_encoding_multiple_parents() {
    let mut provider = BundleBoxProvider::from_packages(&[
        ("a", 10, vec!["b 50..100"]),
        ("b", 55, vec![]),
        ("b", 54, vec![]),
        ("b", 53, vec![]),
        ("b", 52, vec![]),
        ("b", 51, vec![]),
        ("b", 50, vec![]),
        ("b", 42, vec![]),
    ]);

    provider.add_package("c", 10.into(), &[], &["b 0..50"]);
    provider.add_package("d", 10.into(), &[], &["b 0..50"]);
    let error = solve_unsat(provider, &["a", "c", "d"]);
    insta::assert_snapshot!(error);
}

/// Multiple constraints from different parents on the same package.
#[test]
fn test_constrains_multiple_parents() {
    let mut provider = BundleBoxProvider::new();
    for v in 1..=8u32 {
        provider.add_package("pkg", v.into(), &[], &[]);
    }
    provider.add_package("x", 1.into(), &["pkg"], &[]);
    // a constrains pkg to [3,100), forbidding pkg=1 and pkg=2
    provider.add_package("a", 1.into(), &[], &["pkg 3..100"]);
    // b constrains pkg to [0,8), forbidding pkg=8
    provider.add_package("b", 1.into(), &[], &["pkg 0..8"]);

    let requirements = provider.requirements(&["x", "a", "b"]);
    let mut solver = Solver::new(provider);
    let problem = Problem::new().requirements(requirements);
    let solved = solver.solve(problem).unwrap();
    let result = transaction_to_string(solver.provider(), &solved);
    // pkg must be in [3,8) -> 3..7, highest = 7
    assert_snapshot!(result, @r###"
    a=1
    b=1
    pkg=7
    x=1
    "###);
}
mod test_self_conflict {
    use super::*;

    /// When `forbid_self_conflicts` is false, a package that constrains itself
    /// is silently allowed. Some ecosystems (e.g. RPM) explicitly support this.
    /// The real-world examples are structured a bit differently however.
    #[test]
    fn test_self_conflict_allowed() {
        let mut provider = BundleBoxProvider::new();
        // a=1 constrains "a" to [2,100) — version 1 is NOT in that range,
        // so a=1 appears as a non-matching candidate for its own constraint
        // (i.e. a self-conflict).
        provider.add_package("a", 1.into(), &[], &["a 2..100"]);

        let requirements = provider.requirements(&["a"]);
        let config = SolverConfig {
            forbid_self_conflicts: false,
        };
        let mut solver = Solver::new(provider).with_config(config);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).unwrap();
        let result = transaction_to_string(solver.provider(), &solved);
        assert_snapshot!(result, @r"
        a=1
        ");
    }

    /// When `forbid_self_conflicts` is true (the default), a package that
    /// constrains itself is marked uninstallable.
    #[test]
    fn test_self_conflict_forbidden() {
        let mut provider = BundleBoxProvider::new();
        provider.add_package("a", 1.into(), &[], &["a 2..100"]);

        let requirements = provider.requirements(&["a"]);
        let mut solver = Solver::new(provider);
        let problem = Problem::new().requirements(requirements);
        match solver.solve(problem) {
            Ok(_) => panic!("expected unsat due to self-conflict"),
            Err(UnsolvableOrCancelled::Unsolvable(_)) => {}
            Err(UnsolvableOrCancelled::Cancelled(_)) => {
                panic!("expected unsolvable, not cancelled")
            }
        }
    }

    /// `allow_self_conflicts` works correctly when the self-conflicting
    /// package is a transitive dependency discovered in a later solver pass.
    #[test]
    fn test_self_conflict_allowed_transitive() {
        let mut provider = BundleBoxProvider::new();
        // "a" has a self-conflict and is a transitive dep of "app" via "lib".
        provider.add_package("a", 1.into(), &[], &["a 2..100"]);
        provider.add_package("lib", 1.into(), &["a"], &[]);
        provider.add_package("app", 1.into(), &["lib"], &[]);

        let requirements = provider.requirements(&["app"]);
        let config = SolverConfig {
            forbid_self_conflicts: false,
        };
        let mut solver = Solver::new(provider).with_config(config);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).unwrap();
        let result = transaction_to_string(solver.provider(), &solved);
        assert_snapshot!(result, @r"
        a=1
        app=1
        lib=1
        ");
    }

    /// Multiple self-conflicting providers of the SAME capability, enough of
    /// them (>= CONSTRAINS_AUX_ENCODING_THRESHOLD == 4) to trigger the shared
    /// aux-variable constrains encoding. This mirrors the real CentOS case:
    /// several versions of centos-stream-release each provide AND conflict
    /// with `system-release`. Installing any one of them should succeed (it
    /// just excludes the OTHER providers). The `100..200` range matches none of
    /// the existing versions, so every version is a non-matching (forbidden)
    /// candidate of its own constraint, i.e. a self-conflict.
    #[test]
    fn test_self_conflict_multiple_providers() {
        let mut provider = BundleBoxProvider::new();
        for v in 1..=5u32 {
            provider.add_package("a", v.into(), &[], &["a 100..200"]);
        }

        let requirements = provider.requirements(&["a"]);
        let config = SolverConfig {
            forbid_self_conflicts: false,
        };
        let mut solver = Solver::new(provider).with_config(config);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).expect("should be solvable");
        let result = transaction_to_string(solver.provider(), &solved);
        // Exactly one version of "a" should be installed.
        assert_snapshot!(result, @"a=5");
    }

    /// Same shape as above (shared aux encoding), but the highest version —
    /// which builds the shared aux variable — is unsatisfiable, forcing the
    /// solver to fall back to a lower self-conflicting provider that reuses the
    /// aux var. Regression test: the shared aux definition must cover *all*
    /// candidates so the fallback provider is not spuriously uninstallable.
    #[test]
    fn test_self_conflict_multiple_providers_fallback() {
        let mut provider = BundleBoxProvider::new();
        // a=5 pulls in a missing dependency, so it cannot be installed, but the
        // solver considers it first (highest version) and builds the aux var.
        provider.add_package("a", 5.into(), &["missing"], &["a 100..200"]);
        for v in 1..=4u32 {
            provider.add_package("a", v.into(), &[], &["a 100..200"]);
        }

        let requirements = provider.requirements(&["a"]);
        let config = SolverConfig {
            forbid_self_conflicts: false,
        };
        let mut solver = Solver::new(provider).with_config(config);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).expect("should fall back to a=4");
        let result = transaction_to_string(solver.provider(), &solved);
        assert_snapshot!(result, @"a=4");
    }

    /// Control for the above: identical fallback shape but only 3 providers
    /// (< threshold), so the pairwise encoding is used instead of the shared
    /// aux variable. This path was already correct; guard against regressions.
    #[test]
    fn test_self_conflict_pairwise_fallback() {
        let mut provider = BundleBoxProvider::new();
        provider.add_package("a", 3.into(), &["missing"], &["a 100..200"]);
        for v in 1..=2u32 {
            provider.add_package("a", v.into(), &[], &["a 100..200"]);
        }

        let requirements = provider.requirements(&["a"]);
        let config = SolverConfig {
            forbid_self_conflicts: false,
        };
        let mut solver = Solver::new(provider).with_config(config);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).expect("should fall back to a=2");
        let result = transaction_to_string(solver.provider(), &solved);
        assert_snapshot!(result, @"a=2");
    }

    /// With `forbid_self_conflicts` (the default), multiple self-conflicting
    /// providers on the shared-aux path are ALL uninstallable, so the whole
    /// solve is unsat.
    #[test]
    fn test_self_conflict_multiple_providers_forbidden() {
        let mut provider = BundleBoxProvider::new();
        for v in 1..=5u32 {
            provider.add_package("a", v.into(), &[], &["a 100..200"]);
        }

        let requirements = provider.requirements(&["a"]);
        let mut solver = Solver::new(provider);
        let problem = Problem::new().requirements(requirements);
        match solver.solve(problem) {
            Ok(_) => panic!("expected unsat: all providers self-conflict"),
            Err(UnsolvableOrCancelled::Unsolvable(_)) => {}
            Err(UnsolvableOrCancelled::Cancelled(_)) => {
                panic!("expected unsolvable, not cancelled")
            }
        }
    }
}

// ============================================================================
// Decide-queue wake-up scenarios
// ============================================================================
// Each test targets a wake-up path of `solver::decide_queue`. In debug builds
// every decide() call verifies the queue's bookkeeping invariants, so these
// tests check the queue throughout the search, not just the solution.

/// Satisfied-watch break and re-satisfaction: a=2 satisfies its `x 2..3`
/// requirement with x=2, the conflict with b's `x 1..2` undoes that, and
/// after backtracking the requires clauses must become eligible again
/// (parent re-wake) and be satisfiable by x=1. The conflict also bumps x,
/// promoting queued items to the hot queue.
#[test]
fn test_decide_queue_satisfaction_break() {
    let mut provider = BundleBoxProvider::new();
    provider.add_package("x", 1.into(), &[], &[]);
    provider.add_package("x", 2.into(), &[], &[]);
    provider.add_package("a", 1.into(), &["x 1..2"], &[]);
    provider.add_package("a", 2.into(), &["x 2..3"], &[]);
    provider.add_package("b", 1.into(), &["x 1..2"], &[]);

    let requirements = provider.requirements(&["a", "b"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @r###"
    a=1
    b=1
    x=1
    "###);
}

/// Backjump past a parent: mid=2 is undone by the conflict between its
/// `leaf 2..3` requirement and root's explicit `leaf 1..2`, so mid's queued
/// items become ineligible and mid=1's items must be woken afterwards.
#[test]
fn test_decide_queue_backjump_past_parent() {
    let mut provider = BundleBoxProvider::new();
    provider.add_package("leaf", 1.into(), &[], &[]);
    provider.add_package("leaf", 2.into(), &[], &[]);
    provider.add_package("mid", 1.into(), &["leaf 1..2"], &[]);
    provider.add_package("mid", 2.into(), &["leaf 2..3"], &[]);
    provider.add_package("top", 1.into(), &["mid"], &[]);

    let requirements = provider.requirements(&["top", "leaf 1..2"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @r###"
    leaf=1
    mid=1
    top=1
    "###);
}

/// Condition wake-up in both polarities: the condition on `baz; if bar 2..3`
/// completes and breaks as bar flips between 2 and 1 during the conflict
/// with qux's `bar 1..2` requirement.
#[test]
fn test_decide_queue_condition_toggles() {
    let mut provider = BundleBoxProvider::new();
    provider.add_package("bar", 1.into(), &[], &[]);
    provider.add_package("bar", 2.into(), &[], &[]);
    provider.add_package("baz", 1.into(), &[], &[]);
    provider.add_package("foo", 1.into(), &["baz; if bar 2..3"], &[]);
    provider.add_package("qux", 1.into(), &["bar 1..2"], &[]);

    let requirements = provider.requirements(&["foo", "bar", "qux"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @r###"
    bar=1
    foo=1
    qux=1
    "###);
}

/// Mid-solve reset: b=2's constraint on a is encoded only after a=1 is
/// already installed, which reports a conflicting clause, resets the search
/// to level 0 (clearing the decision tracker), and restarts. The queue's
/// trail mirror must survive the reset.
#[test]
fn test_decide_queue_reset_on_late_conflict() {
    let mut provider = BundleBoxProvider::new();
    provider.add_package("a", 1.into(), &[], &[]);
    provider.add_package("b", 1.into(), &[], &[]);
    provider.add_package("b", 2.into(), &[], &["a 2..3"]);

    let requirements = provider.requirements(&["a", "b"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @r###"
    a=1
    b=1
    "###);
}

/// Union requirement naming the same package in several version sets: the
/// queue's name occurrence lists deduplicate the item registration.
#[test]
fn test_decide_queue_union_duplicate_name() {
    let mut provider = BundleBoxProvider::new();
    provider.add_package("x", 1.into(), &[], &[]);
    provider.add_package("x", 3.into(), &[], &[]);
    provider.add_package("a", 1.into(), &["x 0..2 | x 3..4"], &[]);
    provider.add_package("b", 1.into(), &["x 0..2"], &[]);

    let requirements = provider.requirements(&["a", "b"]);
    assert_snapshot!(solve_for_snapshot(provider, &requirements, &[]), @r###"
    a=1
    b=1
    x=1
    "###);
}

mod random;

/// A generated dependency graph: `(name, version, deps)` triples plus root specs.
type GateFuzzGraph = (Vec<(String, u32, Vec<String>)>, Vec<String>);

/// A tiny xorshift RNG used to generate the shared-requires gate fuzz graphs.
struct GateFuzzRng(u64);

impl GateFuzzRng {
    fn new(seed: u64) -> Self {
        Self(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1)
    }

    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

/// Generates a random dependency graph as `(name, version, deps)` triples plus a
/// set of root requirements. Multi-version packages produce requirements with
/// enough candidates to be encoded behind a shared gate, the structure that
/// triggered the stranded-gate bug.
fn gen_gate_fuzz_graph(seed: u64) -> GateFuzzGraph {
    let mut r = GateFuzzRng::new(seed);
    let n = 5 + (r.next() % 6) as usize;
    let names: Vec<String> = (0..n).map(|i| format!("p{i}")).collect();
    let mut pkgs = Vec::new();
    for (i, name) in names.iter().enumerate() {
        let versions = 1 + (r.next() % 5) as u32;
        for v in 1..=versions {
            let num_deps = (r.next() % 4) as usize;
            let mut deps = Vec::new();
            for _ in 0..num_deps {
                let j = (r.next() as usize) % n;
                if j == i {
                    continue;
                }
                if r.next() % 3 == 0 {
                    let lo = 1 + (r.next() % 3) as u32;
                    let hi = lo + 1 + (r.next() % 3) as u32;
                    deps.push(format!("{} {}..{}", names[j], lo, hi));
                } else {
                    deps.push(names[j].clone());
                }
            }
            pkgs.push((name.clone(), v, deps));
        }
    }
    let num_roots = 1 + (r.next() % 3) as usize;
    let roots = (0..num_roots)
        .map(|_| names[(r.next() as usize) % n].clone())
        .collect();
    (pkgs, roots)
}

/// Checks that `sol` is a *complete* solution of `(pkgs, roots)`: every root and
/// every dependency of an installed package is satisfied by an installed
/// package.
fn validate_complete(
    pkgs: &[(String, u32, Vec<String>)],
    roots: &[String],
    sol: &[(String, u32)],
) -> Result<(), String> {
    use std::collections::HashMap;
    let chosen: HashMap<&str, u32> = sol.iter().map(|(n, v)| (n.as_str(), *v)).collect();
    let satisfied = |spec: &str| -> bool {
        let mut it = spec.split_whitespace();
        let name = it.next().unwrap();
        let Some(&cv) = chosen.get(name) else {
            return false;
        };
        match it.next() {
            None => true,
            Some(range) => {
                let mut p = range.split("..");
                let lo: u32 = p.next().unwrap().parse().unwrap();
                let hi: u32 = p.next().unwrap().parse().unwrap();
                cv >= lo && cv < hi
            }
        }
    };
    for root in roots {
        if !satisfied(root) {
            return Err(format!("root `{root}` is unsatisfied"));
        }
    }
    for (name, version) in sol {
        let deps = &pkgs
            .iter()
            .find(|(n, v, _)| n == name && v == version)
            .unwrap()
            .2;
        for dep in deps {
            if !satisfied(dep) {
                return Err(format!(
                    "{name}=={version} requires `{dep}` which is absent"
                ));
            }
        }
    }
    Ok(())
}

/// Solves `(pkgs, roots)` through the async `BundleBoxProvider` with `delay_seed`
/// (which varies the encode/backtrack interleaving). Returns the installed
/// `(name, version)` set, or `None` if the problem is reported unsatisfiable.
fn solve_gate_fuzz(
    pkgs: &[(String, u32, Vec<String>)],
    roots: &[String],
    delay_seed: u64,
) -> Option<Vec<(String, u32)>> {
    let pp: Vec<(&str, u32, Vec<&str>)> = pkgs
        .iter()
        .map(|(n, v, d)| (n.as_str(), *v, d.iter().map(String::as_str).collect()))
        .collect();
    let mut provider = BundleBoxProvider::from_packages(&pp);
    provider.sleep_before_return = true;
    provider.delay_seed = delay_seed;
    let root_specs: Vec<&str> = roots.iter().map(String::as_str).collect();
    let reqs = provider.requirements(&root_specs);
    // A seeded `delay_seed` drives ordering through cooperative polling, not
    // timers, so the runtime needs no time support.
    let rt = tokio::runtime::Builder::new_current_thread()
        .build()
        .unwrap();
    let mut solver = Solver::new(provider).with_runtime(rt);
    let solution = solver.solve(Problem::new().requirements(reqs)).ok()?;
    Some(
        solution
            .iter()
            .map(|s| {
                let display = format!("{}", solver.provider().display_solvable(*s));
                let mut it = display.split('=');
                (
                    it.next().unwrap().to_string(),
                    it.next_back().unwrap().parse().unwrap(),
                )
            })
            .collect(),
    )
}

/// Regression for the shared-requires gate (PR #246): an async-ordering
/// backtrack could strand the gate (unassign it while a requirer stayed
/// installed), silently dropping the gated requirement. This fuzzer-derived
/// graph (`p3==3` requires the gated `p7`) reproduces it across delay seeds;
/// every returned solution must be complete.
#[test]
fn shared_requires_gate_survives_backtrack() {
    let (pkgs, roots) = gen_gate_fuzz_graph(542);
    for delay_seed in 1..=12u64 {
        if let Some(sol) = solve_gate_fuzz(&pkgs, &roots, 542_000 + delay_seed) {
            validate_complete(&pkgs, &roots, &sol).unwrap_or_else(|e| {
                panic!(
                    "delay seed {} produced an incomplete solution: {e}",
                    542_000 + delay_seed
                )
            });
        }
    }
}

mod allow_multiple_versions {
    use super::*;

    /// Installing a multiversion package activates conditions on its matching
    /// versions, even though it has no at-most-one tracker.
    #[test]
    fn test_conditional_requirement() {
        let provider = || {
            let mut provider = BundleBoxProvider::from_packages(&[
                ("kernel", 1, vec![]),
                ("kernel", 2, vec![]),
                ("driver", 1, vec![]),
            ]);
            provider.set_allow_multiple("kernel");
            provider
        };
        for condition in ["kernel", "kernel 1"] {
            insta::allow_duplicates! {
                assert_snapshot!(solve_snapshot(provider(), &["kernel 1", "kernel 2", &format!("driver; if {condition}")]), @r"
                driver=1
                kernel=1
                kernel=2
                ");
            }
        }
        assert_snapshot!(
            "multiversion_all_matching_unsat",
            solve_unsat(provider(), &["kernel 1", "kernel 2", "driver 2; if kernel"])
        );
        assert_snapshot!(
            "multiversion_partial_matching_unsat",
            solve_unsat(
                provider(),
                &["kernel 1", "kernel 2", "driver 2; if kernel 1"]
            )
        );
        assert_snapshot!(solve_snapshot(provider(), &["kernel 2", "driver 2; if kernel 1"]), @"kernel=2");
    }

    /// Non-overlapping version requirements are unsolvable without `allow_multiple`.
    #[test]
    fn test_non_overlapping_requirements_unsat_without_allow_multiple() {
        let mut provider = BundleBoxProvider::new();
        provider.add_package("kernel", 1.into(), &[], &[]);
        provider.add_package("kernel", 2.into(), &[], &[]);
        provider.add_package("kernel", 3.into(), &[], &[]);
        provider.add_package("kmod-a", 1.into(), &["kernel 1..2"], &[]);
        provider.add_package("kmod-b", 1.into(), &["kernel 3..4"], &[]);

        let result = solve_unsat(provider, &["kmod-a", "kmod-b"]);
        assert_snapshot!(result);
    }

    /// When `allow_multiple` is set, non-overlapping version requirements
    /// from different dependents are solved by installing multiple versions.
    #[test]
    fn test_non_overlapping_requirements() {
        let mut provider = BundleBoxProvider::new();
        provider.add_package("kernel", 1.into(), &[], &[]);
        provider.add_package("kernel", 2.into(), &[], &[]);
        provider.add_package("kernel", 3.into(), &[], &[]);
        provider.set_allow_multiple("kernel");
        provider.add_package("kmod-a", 1.into(), &["kernel 1..2"], &[]);
        provider.add_package("kmod-b", 1.into(), &["kernel 3..4"], &[]);

        let requirements = provider.requirements(&["kmod-a", "kmod-b"]);
        let mut solver = Solver::new(provider);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).unwrap();
        let result = transaction_to_string(solver.provider(), &solved);
        assert_snapshot!(result, @r"
    kernel=1
    kernel=3
    kmod-a=1
    kmod-b=1
    ");
    }

    /// When dependents' version requirements overlap, each requirement independently
    /// selects its best (highest) candidate. Here kmod-a picks kernel=2 (highest in 1..3)
    /// and kmod-b picks kernel=3 (highest in 2..4), so both are installed even though
    /// kernel=2 alone would satisfy both requirements.
    ///
    /// This is actually NOT ideal - installing only kernel=2 would be optimal - but resolving
    /// overlapping ranges to a single common version would require additional optimization in
    /// the solver (e.g. soft forbid clauses or a post-solve minimization pass).
    #[test]
    fn test_overlapping_requirements() {
        let mut provider = BundleBoxProvider::new();
        provider.add_package("kernel", 1.into(), &[], &[]);
        provider.add_package("kernel", 2.into(), &[], &[]);
        provider.add_package("kernel", 3.into(), &[], &[]);
        provider.set_allow_multiple("kernel");
        provider.add_package("kmod-a", 1.into(), &["kernel 1..3"], &[]);
        provider.add_package("kmod-b", 1.into(), &["kernel 2..4"], &[]);

        let requirements = provider.requirements(&["kmod-a", "kmod-b"]);
        let mut solver = Solver::new(provider);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).unwrap();
        let result = transaction_to_string(solver.provider(), &solved);
        assert_snapshot!(result, @r"
    kernel=2
    kernel=3
    kmod-a=1
    kmod-b=1
    ");
    }

    /// `allow_multiple` works correctly when the multiversion package is required by a
    /// transitive dependency discovered in a later solver pass (i.e. a different
    /// Encoder invocation than the one that first processed the package's candidates).
    /// Uses two `allow_multiple` packages with version-pinned dependencies between them:
    /// each kmod version is built against a specific kernel, so installing multiple kmod
    /// versions transitively pulls in multiple kernels.
    ///
    /// The explanation may sound a bit tormented, but it exists to catch a regression
    /// encountered with the original implementation.
    #[test]
    fn test_allow_multiple_transitive() {
        let mut provider = BundleBoxProvider::new();
        provider.add_package("kernel", 1.into(), &[], &[]);
        provider.add_package("kernel", 2.into(), &[], &[]);
        provider.add_package("kernel", 3.into(), &[], &[]);
        provider.set_allow_multiple("kernel");
        provider.add_package("kmod", 1.into(), &["kernel 1..2"], &[]);
        provider.add_package("kmod", 2.into(), &["kernel 2..3"], &[]);
        provider.add_package("kmod", 3.into(), &["kernel 3..4"], &[]);
        provider.set_allow_multiple("kmod");
        provider.add_package("app-old", 1.into(), &["kmod 1..2"], &[]);
        provider.add_package("app-new", 1.into(), &["kmod 3..4"], &[]);

        let requirements = provider.requirements(&["app-old", "app-new"]);
        let mut solver = Solver::new(provider);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).unwrap();
        let result = transaction_to_string(solver.provider(), &solved);
        assert_snapshot!(result, @r"
    app-new=1
    app-old=1
    kernel=1
    kernel=3
    kmod=1
    kmod=3
    ");
    }

    /// Soft requirements model the "already installed" scenario: the solver tries to keep
    /// each requested version, but when one is excluded the solve still succeeds with the
    /// multiple remaining versions.
    #[test]
    fn test_soft_requirements_with_allow_multiple() {
        let mut provider = BundleBoxProvider::new();
        provider.add_package("kernel", 1.into(), &[], &[]);
        provider.add_package("kernel", 2.into(), &[], &[]);
        provider.add_package("kernel", 3.into(), &[], &[]);
        provider.set_allow_multiple("kernel");
        provider.exclude("kernel", 1, "retracted due to security issue");

        let k1 = provider.solvable_id("kernel", 1u32);
        let k2 = provider.solvable_id("kernel", 2u32);
        let k3 = provider.solvable_id("kernel", 3u32);
        let requirements = provider.requirements(&["kernel"]);
        let mut solver = Solver::new(provider);
        let problem = Problem::new()
            .requirements(requirements)
            .soft_requirements(vec![k1, k2, k3]);
        let solved = solver.solve(problem).unwrap();
        let result = transaction_to_string(solver.provider(), &solved);
        assert_snapshot!(result, @r"
    kernel=2
    kernel=3
    ");
    }
}

mod forbid_registration_regression {
    use super::*;

    /// Solves a simple provider built from `packages` for the given root specs
    /// and returns the sorted transaction string.
    fn solve_to_string(packages: &[(&str, u32, Vec<&str>)], specs: &[&str]) -> String {
        let mut provider = BundleBoxProvider::from_packages(packages);
        let requirements = provider.requirements(specs);
        let mut solver = Solver::new(provider);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).unwrap();
        transaction_to_string(solver.provider(), &solved)
    }

    /// A union over two non-overlapping version sets of the same package must
    /// install exactly one version. Both lists must land in the same
    /// `pending_forbid_clauses` bucket so the forbid-multiple clause is built.
    #[test]
    fn test_union_same_package_single_version() {
        let result = solve_to_string(
            &[("x", 1, vec![]), ("x", 2, vec![]), ("x", 3, vec![])],
            &["x 1..2 | x 3..4"],
        );
        // Exactly one version of `x` must be selected: the forbid-multiple
        // clause has to be registered for both candidate lists.
        assert_eq!(result.matches("x=").count(), 1, "{result}");
        assert_snapshot!(result, @"x=1");
    }

    /// Overlapping same-name version sets share candidate variables. The global
    /// `forbid_seen` dedup must keep the duplicate from being pushed twice
    /// while still registering every distinct candidate.
    #[test]
    fn test_union_overlapping_same_package_dedup() {
        let result = solve_to_string(
            &[("x", 1, vec![]), ("x", 2, vec![]), ("x", 3, vec![])],
            &["x 1..3 | x 2..4"],
        );
        assert_eq!(result.matches("x=").count(), 1, "{result}");
        assert_snapshot!(result, @"x=2");
    }

    /// An empty candidate list in the *first* version set of a union must be
    /// skipped without disturbing the following non-empty list.
    #[test]
    fn test_union_empty_first_candidate_list() {
        let result = solve_to_string(&[("a", 1, vec![]), ("b", 1, vec![])], &["a 5..6 | b 1..2"]);
        assert_snapshot!(result, @"b=1");
    }

    /// An empty candidate list in a *later* version set of a union must also be
    /// skipped while the earlier list still registers its forbid target.
    #[test]
    fn test_union_empty_second_candidate_list() {
        let result = solve_to_string(&[("x", 1, vec![]), ("x", 2, vec![])], &["x 1..2 | x 5..6"]);
        assert_snapshot!(result, @"x=1");
    }

    /// A locked solvable combined with a union requirement: the lock forbids the
    /// non-locked candidates, so the union branch containing them resolves to the
    /// locked version.
    #[test]
    fn test_locked_through_union() {
        let mut provider = BundleBoxProvider::from_packages(&[
            ("x", 1, vec![]),
            ("x", 2, vec![]),
            ("x", 3, vec![]),
        ]);
        provider.set_locked("x", 1);

        let requirements = provider.requirements(&["x 2..3 | x 1..2"]);
        let mut solver = Solver::new(provider);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).unwrap();
        let result = transaction_to_string(solver.provider(), &solved);
        assert_snapshot!(result, @"x=1");
    }

    /// An excluded solvable inside a union branch: the exclusion clause forces
    /// that branch off and the other union branch is selected.
    #[test]
    fn test_excluded_through_union() {
        let mut provider = BundleBoxProvider::from_packages(&[
            ("x", 1, vec![]),
            ("x", 2, vec![]),
            ("x", 3, vec![]),
        ]);
        provider.exclude("x", 2, "it is externally excluded");

        let requirements = provider.requirements(&["x 2..3 | x 1..2"]);
        let mut solver = Solver::new(provider);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).unwrap();
        let result = transaction_to_string(solver.provider(), &solved);
        assert_snapshot!(result, @"x=1");
    }

    /// A union whose members are an `allow_multiple` package and a *normal*
    /// package: skipping forbid registration for the multiversion member must
    /// not leak into the sibling member. `single` is forced to version 2 while
    /// the union offers `single=1`; without the normal package's forbid clause
    /// both `single=1` and `single=2` would be installable.
    #[test]
    fn test_allow_multiple_does_not_disable_forbid_for_sibling_union_member() {
        let mut provider = BundleBoxProvider::from_packages(&[
            ("multi", 0, vec![]),
            ("single", 1, vec![]),
            ("single", 2, vec![]),
            ("app-a", 1, vec!["multi 0..1 | single 1..2"]),
            ("app-b", 1, vec!["single 2..3"]),
        ]);
        provider.set_allow_multiple("multi");

        let requirements = provider.requirements(&["app-a", "app-b"]);
        let mut solver = Solver::new(provider);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).unwrap();
        let result = transaction_to_string(solver.provider(), &solved);
        assert_snapshot!(result, @r"
    app-a=1
    app-b=1
    multi=0
    single=2
    ");
    }

    /// `allow_multiple` combined with an empty candidate list and a union, all
    /// reached transitively: `helper 2..3` has no candidates (empty list is
    /// skipped) while the two non-overlapping `multi` ranges install two
    /// versions because forbid clauses are (correctly) suppressed for it.
    #[test]
    fn test_allow_multiple_union_with_empty_branch_transitive() {
        let mut provider = BundleBoxProvider::from_packages(&[
            ("multi", 1, vec![]),
            ("multi", 2, vec![]),
            ("multi", 3, vec![]),
            ("helper", 1, vec![]),
            ("app-a", 1, vec!["multi 1..2 | helper 2..3"]),
            ("app-b", 1, vec!["multi 3..4"]),
        ]);
        provider.set_allow_multiple("multi");

        let requirements = provider.requirements(&["app-a", "app-b"]);
        let mut solver = Solver::new(provider);
        let problem = Problem::new().requirements(requirements);
        let solved = solver.solve(problem).unwrap();
        let result = transaction_to_string(solver.provider(), &solved);
        assert_snapshot!(result, @r"
    app-a=1
    app-b=1
    multi=1
    multi=3
    ");
    }
}
