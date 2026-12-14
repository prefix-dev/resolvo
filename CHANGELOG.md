# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.13.3](https://github.com/prefix-dev/resolvo/compare/resolvo-v0.13.2...resolvo-v0.13.3) - 2026-12-14

### Fixed

- report each root constraint once in conflict explanations ([#373](https://github.com/prefix-dev/resolvo/pull/373))

## [0.13.2](https://github.com/prefix-dev/resolvo/compare/resolvo-v0.13.1...resolvo-v0.13.2) - 2026-12-14

### Added

- expose the solver cache ([#371](https://github.com/prefix-dev/resolvo/pull/371))

### Fixed

- ignore constraints that exclude their own solvable ([#367](https://github.com/prefix-dev/resolvo/pull/367))

### Other

- point to the sudoku example for usage ([#370](https://github.com/prefix-dev/resolvo/pull/370))

## [0.13.1](https://github.com/prefix-dev/resolvo/compare/resolvo-v0.13.0...resolvo-v0.13.1) - 2026-12-14

### Fixed

- group candidates by solvable name for forbid clauses ([#368](https://github.com/prefix-dev/resolvo/pull/368))

### Other

- bump serde_json from 1.0.154 to 1.0.157 ([#365](https://github.com/prefix-dev/resolvo/pull/365))
- bump ahash from 0.8.15 to 0.8.17 ([#364](https://github.com/prefix-dev/resolvo/pull/364))
- bump rand from 0.10.4 to 0.10.5 ([#366](https://github.com/prefix-dev/resolvo/pull/366))
- bump console from 0.16.6 to 0.16.8 ([#362](https://github.com/prefix-dev/resolvo/pull/362))
- bump serde from 1.0.229 to 1.0.230 ([#363](https://github.com/prefix-dev/resolvo/pull/363))
- *(ci)* bump zgosalvez/github-actions-ensure-sha-pinned-actions ([#361](https://github.com/prefix-dev/resolvo/pull/361))
- adaptively encode transitive dependencies ([#359](https://github.com/prefix-dev/resolvo/pull/359))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.148 to 0.5.149 ([#358](https://github.com/prefix-dev/resolvo/pull/358))

## [0.13.0](https://github.com/prefix-dev/resolvo/compare/resolvo-v0.12.2...resolvo-v0.13.0) - 2026-12-03

### Added

- *(conflict)* label the requirements conflicts point at ([#350](https://github.com/prefix-dev/resolvo/pull/350))
- clearer unsat reports for requirements without candidates ([#344](https://github.com/prefix-dev/resolvo/pull/344))
- clearer unsat reports (name conflict partners, show the culprit, deterministic blame) ([#336](https://github.com/prefix-dev/resolvo/pull/336))

### Fixed

- replace FrozenCopyMap with RefCell<HashMap> ([#355](https://github.com/prefix-dev/resolvo/pull/355))
- encode conditions using matching candidates ([#351](https://github.com/prefix-dev/resolvo/pull/351))
- preserve conditions in conflict-reporting hints ([#348](https://github.com/prefix-dev/resolvo/pull/348))
- [**breaking**] let display_merged_solvables borrow from the solvables slice ([#345](https://github.com/prefix-dev/resolvo/pull/345))
- re-derive encoder-assigned literals after backjumps and keep soft runs above their level ([#347](https://github.com/prefix-dev/resolvo/pull/347))
- retain shared dependencies in requested conflict summaries ([#346](https://github.com/prefix-dev/resolvo/pull/346))
- iterate all entries of a sparse Mapping ([#319](https://github.com/prefix-dev/resolvo/pull/319))

### Other

- check random problems against a SAT oracle ([#357](https://github.com/prefix-dev/resolvo/pull/357))
- update condition_is_rederived_after_backtracking snapshot ([#354](https://github.com/prefix-dev/resolvo/pull/354))
- add pull request template ([#349](https://github.com/prefix-dev/resolvo/pull/349))
- cover unsat reports for cycles and shared subtrees ([#343](https://github.com/prefix-dev/resolvo/pull/343))
- bump rand from 0.10.3 to 0.10.4 ([#334](https://github.com/prefix-dev/resolvo/pull/334))
- bump ahash from 0.8.12 to 0.8.15 ([#337](https://github.com/prefix-dev/resolvo/pull/337))
- *(ci)* bump actions-rust-lang/setup-rust-toolchain ([#331](https://github.com/prefix-dev/resolvo/pull/331))
- *(ci)* bump prefix-dev/setup-pixi from 0.10.2 to 0.11.3 ([#329](https://github.com/prefix-dev/resolvo/pull/329))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.139 to 0.5.148 ([#330](https://github.com/prefix-dev/resolvo/pull/330))
- *(ci)* bump zgosalvez/github-actions-ensure-sha-pinned-actions ([#327](https://github.com/prefix-dev/resolvo/pull/327))
- bump chumsky from 0.13.0 to 0.14.2 ([#333](https://github.com/prefix-dev/resolvo/pull/333))
- bump clap from 4.6.7 to 4.6.10 ([#339](https://github.com/prefix-dev/resolvo/pull/339))
- bump anyhow from 1.0.104 to 1.0.105 ([#338](https://github.com/prefix-dev/resolvo/pull/338))
- bump insta from 1.48.0 to 1.49.0 ([#312](https://github.com/prefix-dev/resolvo/pull/312))
- bump tokio from 1.53.1 to 1.54.1 ([#326](https://github.com/prefix-dev/resolvo/pull/326))
- bump proptest from 1.11.0 to 1.12.0 ([#324](https://github.com/prefix-dev/resolvo/pull/324))
- bump serde_json from 1.0.151 to 1.0.154 ([#323](https://github.com/prefix-dev/resolvo/pull/323))
- test C++ bindings on macos-15-intel instead of the retired macOS-14 ([#340](https://github.com/prefix-dev/resolvo/pull/340))

## [0.12.2](https://github.com/prefix-dev/resolvo/compare/resolvo-v0.12.1...resolvo-v0.12.2) - 2026-10-08

### Other

- update Rust toolchain to 1.97.1 ([#308](https://github.com/prefix-dev/resolvo/pull/308))
- Change Rust toolchain version to 1.97.1
- bump console from 0.16.4 to 0.16.6 ([#299](https://github.com/prefix-dev/resolvo/pull/299))
- *(ci)* bump actions-rust-lang/setup-rust-toolchain ([#300](https://github.com/prefix-dev/resolvo/pull/300))
- *(ci)* bump zgosalvez/github-actions-ensure-sha-pinned-actions ([#304](https://github.com/prefix-dev/resolvo/pull/304))
- bump rand from 0.10.2 to 0.10.3 ([#305](https://github.com/prefix-dev/resolvo/pull/305))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.132 to 0.5.139 ([#303](https://github.com/prefix-dev/resolvo/pull/303))
- bump clap from 4.6.6 to 4.6.7 ([#302](https://github.com/prefix-dev/resolvo/pull/302))
- bump indexmap from 2.14.1 to 2.14.2 ([#297](https://github.com/prefix-dev/resolvo/pull/297))
- process requirement candidates once ([#307](https://github.com/prefix-dev/resolvo/pull/307))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.131 to 0.5.132 ([#294](https://github.com/prefix-dev/resolvo/pull/294))
- bump indexmap from 2.14.0 to 2.14.1 ([#295](https://github.com/prefix-dev/resolvo/pull/295))
- *(ci)* bump prefix-dev/setup-pixi from 0.10.1 to 0.10.2 ([#291](https://github.com/prefix-dev/resolvo/pull/291))

## [0.12.1](https://github.com/prefix-dev/resolvo/compare/resolvo-v0.12.0...resolvo-v0.12.1) - 2026-08-27

### Other

- bump rand from 0.9.3 to 0.10.2 ([#282](https://github.com/prefix-dev/resolvo/pull/282))
- bump chumsky from 0.10.1 to 0.13.0 ([#281](https://github.com/prefix-dev/resolvo/pull/281))
- avoid boxing provider futures for the default runtime ([#290](https://github.com/prefix-dev/resolvo/pull/290))
- bypass try_join_all for single requirements ([#289](https://github.com/prefix-dev/resolvo/pull/289))
- use native words in IndexedSet and hoist forbid-name lookup ([#288](https://github.com/prefix-dev/resolvo/pull/288))
- bump clap from 4.5.60 to 4.6.6 ([#278](https://github.com/prefix-dev/resolvo/pull/278))
- bump tracing-subscriber from 0.3.20 to 0.3.23 ([#285](https://github.com/prefix-dev/resolvo/pull/285))
- bump cbindgen from 0.29.0 to 0.29.4 ([#286](https://github.com/prefix-dev/resolvo/pull/286))
- bump serde_json from 1.0.141 to 1.0.151 ([#287](https://github.com/prefix-dev/resolvo/pull/287))
- bump futures from 0.3.31 to 0.3.34 ([#283](https://github.com/prefix-dev/resolvo/pull/283))
- bump anyhow from 1.0.98 to 1.0.104 ([#284](https://github.com/prefix-dev/resolvo/pull/284))
- bump async-std from 1.13.1 to 1.13.2 ([#279](https://github.com/prefix-dev/resolvo/pull/279))
- bump tokio from 1.46.1 to 1.53.1 ([#280](https://github.com/prefix-dev/resolvo/pull/280))
- bump tracing from 0.1.41 to 0.1.44 ([#277](https://github.com/prefix-dev/resolvo/pull/277))
- *(ci)* bump zgosalvez/github-actions-ensure-sha-pinned-actions ([#274](https://github.com/prefix-dev/resolvo/pull/274))
- bump proptest from 1.7.0 to 1.11.0 ([#276](https://github.com/prefix-dev/resolvo/pull/276))
- bump bitvec from 1.0.1 to 1.1.1 ([#275](https://github.com/prefix-dev/resolvo/pull/275))
- *(ci)* bump prefix-dev/setup-pixi from 0.10.0 to 0.10.1 ([#262](https://github.com/prefix-dev/resolvo/pull/262))
- *(ci)* bump zgosalvez/github-actions-ensure-sha-pinned-actions ([#263](https://github.com/prefix-dev/resolvo/pull/263))
- bump event-listener from 5.4.0 to 5.4.2 ([#264](https://github.com/prefix-dev/resolvo/pull/264))
- bump csv from 1.3.1 to 1.4.0 ([#265](https://github.com/prefix-dev/resolvo/pull/265))
- bump itertools from 0.14.0 to 0.15.0 ([#266](https://github.com/prefix-dev/resolvo/pull/266))
- bump console from 0.16.0 to 0.16.4 ([#267](https://github.com/prefix-dev/resolvo/pull/267))
- bump version-ranges from 0.1.1 to 0.1.3 ([#268](https://github.com/prefix-dev/resolvo/pull/268))
- bump indexmap from 2.10.0 to 2.14.0 ([#270](https://github.com/prefix-dev/resolvo/pull/270))
- bump clap from 4.5.41 to 4.5.60 ([#271](https://github.com/prefix-dev/resolvo/pull/271))
- bump petgraph from 0.8.2 to 0.8.3 ([#273](https://github.com/prefix-dev/resolvo/pull/273))
- bump tracing-test from 0.2.5 to 0.2.6 ([#269](https://github.com/prefix-dev/resolvo/pull/269))
- bump insta from 1.43.1 to 1.48.0 ([#272](https://github.com/prefix-dev/resolvo/pull/272))
- bump slab from 0.4.10 to 0.4.12 ([#261](https://github.com/prefix-dev/resolvo/pull/261))
- bump rand from 0.9.2 to 0.9.3 ([#260](https://github.com/prefix-dev/resolvo/pull/260))
- bump tracing-subscriber from 0.3.19 to 0.3.20 ([#259](https://github.com/prefix-dev/resolvo/pull/259))
- Convert rust-toolchain to TOML format
- *(ci)* bump actions/checkout from 7.0.0 to 7.0.1 ([#257](https://github.com/prefix-dev/resolvo/pull/257))

## [0.12.0](https://github.com/prefix-dev/resolvo/compare/resolvo-v0.11.1...resolvo-v0.12.0) - 2026-07-24

### Added

- [**breaking**] support multiversion packages ([#239](https://github.com/prefix-dev/resolvo/pull/239))

### Fixed

- update pixi lock file ([#249](https://github.com/prefix-dev/resolvo/pull/249))
- report the exclusion reason for an excluded locked solvable ([#255](https://github.com/prefix-dev/resolvo/pull/255))

### Other

- *(ci)* bump actions/checkout from 6.0.3 to 7.0.0 ([#248](https://github.com/prefix-dev/resolvo/pull/248))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.129 to 0.5.130 ([#244](https://github.com/prefix-dev/resolvo/pull/244))
- *(ci)* bump actions-rust-lang/setup-rust-toolchain ([#250](https://github.com/prefix-dev/resolvo/pull/250))
- *(ci)* bump zgosalvez/github-actions-ensure-sha-pinned-actions ([#251](https://github.com/prefix-dev/resolvo/pull/251))
- *(ci)* bump prefix-dev/setup-pixi from 0.9.6 to 0.10.0 ([#253](https://github.com/prefix-dev/resolvo/pull/253))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.130 to 0.5.131 ([#254](https://github.com/prefix-dev/resolvo/pull/254))

## [0.11.1](https://github.com/prefix-dev/resolvo/compare/resolvo-v0.11.0...resolvo-v0.11.1) - 2026-06-17

### Added

- document dense ids and add a runnable C++ sudoku example ([#241](https://github.com/prefix-dev/resolvo/pull/241))

### Other

- share the requires disjunction across requirers with a gate variable per requirement ([#246](https://github.com/prefix-dev/resolvo/pull/246))
- watch the highest-decision-level literal in learned clauses ([#245](https://github.com/prefix-dev/resolvo/pull/245))
- release resolvo-cpp v0.4.0 ([#243](https://github.com/prefix-dev/resolvo/pull/243))

## [0.11.0](https://github.com/prefix-dev/resolvo/compare/resolvo-v0.10.4...resolvo-v0.11.0) - 2026-06-12

### Fixed

- don't merge conflict nodes with distinct requirements ([#233](https://github.com/prefix-dev/resolvo/pull/233))

### Other

- replace RELEASE_PLZ_TOKEN with octo-sts ([#240](https://github.com/prefix-dev/resolvo/pull/240))
- defer candidate loading for conditional requirements ([#237](https://github.com/prefix-dev/resolvo/pull/237))
- incremental work queue for decide() ([#238](https://github.com/prefix-dev/resolvo/pull/238))
- encode shared constraints with an auxiliary variable per version set ([#236](https://github.com/prefix-dev/resolvo/pull/236))
- *(ci)* bump actions/checkout from 6.0.2 to 6.0.3 ([#235](https://github.com/prefix-dev/resolvo/pull/235))
- Fix panic in add_pending_forbid_clauses during conflict detection ([#231](https://github.com/prefix-dev/resolvo/pull/231))
- [**breaking**] add explicit layout of externally provided ids ([#224](https://github.com/prefix-dev/resolvo/pull/224))

## [0.10.4](https://github.com/prefix-dev/resolvo/compare/resolvo-v0.10.3...resolvo-v0.10.4) - 2026-06-02

### Other

- Add Pool::iter_solvables() ([#229](https://github.com/prefix-dev/resolvo/pull/229))
- *(ci)* bump prefix-dev/setup-pixi from 0.9.5 to 0.9.6 ([#227](https://github.com/prefix-dev/resolvo/pull/227))
- fix duplicated header and reorder entries in CHANGELOG ([#226](https://github.com/prefix-dev/resolvo/pull/226))
- minor performance optimizations ([#223](https://github.com/prefix-dev/resolvo/pull/223))

## [0.10.3](https://github.com/prefix-dev/resolvo/compare/resolvo-v0.10.2...resolvo-v0.10.3) - 2026-05-20

### Other

- encoding optimizations ([#221](https://github.com/prefix-dev/resolvo/pull/221))
- *(ci)* bump zgosalvez/github-actions-ensure-sha-pinned-actions from 5.0.3 to 5.0.4 ([#215](https://github.com/prefix-dev/resolvo/pull/215))
- *(ci)* bump actions-rust-lang/setup-rust-toolchain from 1.15.4 to 1.16.1 ([#218](https://github.com/prefix-dev/resolvo/pull/218))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.128 to 0.5.129 ([#219](https://github.com/prefix-dev/resolvo/pull/219))
- Add an example sudoku solver ([#220](https://github.com/prefix-dev/resolvo/pull/220))
- *(ci)* bump prefix-dev/setup-pixi from 0.9.4 to 0.9.5 ([#216](https://github.com/prefix-dev/resolvo/pull/216))
- *(ci)* bump zgosalvez/github-actions-ensure-sha-pinned-actions ([#214](https://github.com/prefix-dev/resolvo/pull/214))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.127 to 0.5.128 ([#211](https://github.com/prefix-dev/resolvo/pull/211))
- *(ci)* bump actions-rust-lang/setup-rust-toolchain ([#212](https://github.com/prefix-dev/resolvo/pull/212))
- *(ci)* bump zgosalvez/github-actions-ensure-sha-pinned-actions ([#213](https://github.com/prefix-dev/resolvo/pull/213))
- *(ci)* bump actions-rust-lang/setup-rust-toolchain ([#209](https://github.com/prefix-dev/resolvo/pull/209))
- *(ci)* bump zgosalvez/github-actions-ensure-sha-pinned-actions ([#210](https://github.com/prefix-dev/resolvo/pull/210))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.126 to 0.5.127 ([#208](https://github.com/prefix-dev/resolvo/pull/208))
- *(ci)* bump actions/checkout from 6.0.1 to 6.0.2 ([#204](https://github.com/prefix-dev/resolvo/pull/204))
- *(ci)* bump prefix-dev/setup-pixi from 0.9.3 to 0.9.4 ([#205](https://github.com/prefix-dev/resolvo/pull/205))
- *(ci)* bump zgosalvez/github-actions-ensure-sha-pinned-actions ([#206](https://github.com/prefix-dev/resolvo/pull/206))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.121 to 0.5.126 ([#207](https://github.com/prefix-dev/resolvo/pull/207))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.120 to 0.5.121 ([#200](https://github.com/prefix-dev/resolvo/pull/200))
- *(ci)* bump zgosalvez/github-actions-ensure-sha-pinned-actions ([#197](https://github.com/prefix-dev/resolvo/pull/197))
- *(ci)* bump actions-rust-lang/rustfmt from 1.1.1 to 1.1.2 ([#196](https://github.com/prefix-dev/resolvo/pull/196))
- update banner to new style ([#194](https://github.com/prefix-dev/resolvo/pull/194))

## [0.10.2](https://github.com/prefix-dev/resolvo/compare/resolvo-v0.10.1...resolvo-v0.10.2) - 2025-12-09

### Added

- update rust to 1.89.0 toolchain and add 1.85.1 msrv ([#167](https://github.com/prefix-dev/resolvo/pull/167))

### Fixed

- make all pub types nameable ([#193](https://github.com/prefix-dev/resolvo/pull/193))

### Other

- *(ci)* bump MarcoIeni/release-plz-action from 0.5.119 to 0.5.120 ([#190](https://github.com/prefix-dev/resolvo/pull/190))
- *(ci)* bump actions/checkout from 6.0.0 to 6.0.1 ([#191](https://github.com/prefix-dev/resolvo/pull/191))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.118 to 0.5.119 ([#189](https://github.com/prefix-dev/resolvo/pull/189))
- *(ci)* bump actions/checkout from 5.0.0 to 6.0.0 ([#186](https://github.com/prefix-dev/resolvo/pull/186))
- *(ci)* bump prefix-dev/setup-pixi from 0.9.1 to 0.9.3 ([#183](https://github.com/prefix-dev/resolvo/pull/183))
- *(ci)* bump prefix-dev/setup-pixi from 0.9.0 to 0.9.1 ([#177](https://github.com/prefix-dev/resolvo/pull/177))
- *(ci)* bump zgosalvez/github-actions-ensure-sha-pinned-actions ([#179](https://github.com/prefix-dev/resolvo/pull/179))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.117 to 0.5.118 ([#181](https://github.com/prefix-dev/resolvo/pull/181))
- *(ci)* bump actions-rust-lang/setup-rust-toolchain ([#180](https://github.com/prefix-dev/resolvo/pull/180))
- *(ci)* bump actions-rust-lang/setup-rust-toolchain ([#176](https://github.com/prefix-dev/resolvo/pull/176))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.114 to 0.5.117 ([#175](https://github.com/prefix-dev/resolvo/pull/175))
- *(ci)* bump actions-rust-lang/setup-rust-toolchain ([#172](https://github.com/prefix-dev/resolvo/pull/172))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.112 to 0.5.114 ([#173](https://github.com/prefix-dev/resolvo/pull/173))
- *(ci)* bump actions-rust-lang/setup-rust-toolchain ([#171](https://github.com/prefix-dev/resolvo/pull/171))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.110 to 0.5.112 ([#169](https://github.com/prefix-dev/resolvo/pull/169))
- *(ci)* bump prefix-dev/setup-pixi from 0.8.14 to 0.9.0 ([#170](https://github.com/prefix-dev/resolvo/pull/170))
- *(ci)* bump actions/checkout from 4.2.2 to 5.0.0 ([#165](https://github.com/prefix-dev/resolvo/pull/165))

## [0.10.1](https://github.com/prefix-dev/resolvo/compare/resolvo-v0.10.0...resolvo-v0.10.1) - 2025-07-30

### Other

- strip whitespace if version set empty ([#164](https://github.com/prefix-dev/resolvo/pull/164))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.109 to 0.5.110 ([#161](https://github.com/prefix-dev/resolvo/pull/161))
- *(ci)* bump prefix-dev/setup-pixi from 0.8.12 to 0.8.14 ([#160](https://github.com/prefix-dev/resolvo/pull/160))

## [0.10.0](https://github.com/prefix-dev/resolvo/compare/resolvo-v0.9.1...resolvo-v0.10.0) - 2025-07-23

### Added

- [**breaking**] add support for conditional dependencies ([#136](https://github.com/prefix-dev/resolvo/pull/136))

### Other

- *(ci)* bump MarcoIeni/release-plz-action from 0.5.108 to 0.5.109 ([#156](https://github.com/prefix-dev/resolvo/pull/156))
- *(ci)* bump prefix-dev/setup-pixi from 0.8.11 to 0.8.12 ([#157](https://github.com/prefix-dev/resolvo/pull/157))
- update all dependencies ([#154](https://github.com/prefix-dev/resolvo/pull/154))
- *(ci)* bump prefix-dev/setup-pixi from 0.8.10 to 0.8.11 ([#155](https://github.com/prefix-dev/resolvo/pull/155))
- bump petgrpah version ([#153](https://github.com/prefix-dev/resolvo/pull/153))
- making graph structs public for external consumption ([#152](https://github.com/prefix-dev/resolvo/pull/152))
- *(ci)* bump actions-rust-lang/setup-rust-toolchain ([#149](https://github.com/prefix-dev/resolvo/pull/149))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.107 to 0.5.108 ([#150](https://github.com/prefix-dev/resolvo/pull/150))
- *(ci)* bump zgosalvez/github-actions-ensure-sha-pinned-actions ([#141](https://github.com/prefix-dev/resolvo/pull/141))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.105 to 0.5.107 ([#142](https://github.com/prefix-dev/resolvo/pull/142))
- *(ci)* bump prefix-dev/setup-pixi from 0.8.8 to 0.8.10 ([#144](https://github.com/prefix-dev/resolvo/pull/144))
- make ConflictGraph simplify public ([#147](https://github.com/prefix-dev/resolvo/pull/147))
- add Clone to ConflictGraph ([#145](https://github.com/prefix-dev/resolvo/pull/145))
- *(ci)* bump zgosalvez/github-actions-ensure-sha-pinned-actions ([#135](https://github.com/prefix-dev/resolvo/pull/135))
- *(ci)* bump actions-rust-lang/setup-rust-toolchain ([#134](https://github.com/prefix-dev/resolvo/pull/134))
- *(ci)* bump prefix-dev/setup-pixi from 0.8.7 to 0.8.8 ([#130](https://github.com/prefix-dev/resolvo/pull/130))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.104 to 0.5.105 ([#129](https://github.com/prefix-dev/resolvo/pull/129))

## [0.9.1](https://github.com/prefix-dev/resolvo/compare/resolvo-v0.9.0...resolvo-v0.9.1) - 2025-05-05

### Fixed

- fix typo ([#133](https://github.com/prefix-dev/resolvo/pull/133))
- bump ubuntu runner version ([#127](https://github.com/prefix-dev/resolvo/pull/127))

### Other

- add diagnostics ([#85](https://github.com/prefix-dev/resolvo/pull/85))
- bump to edition 2024 ([#132](https://github.com/prefix-dev/resolvo/pull/132))
- encoding of clauses ([#131](https://github.com/prefix-dev/resolvo/pull/131))
- clean-up ownership ([#109](https://github.com/prefix-dev/resolvo/pull/109))

## [0.9.0](https://github.com/prefix-dev/resolvo/compare/resolvo-v0.8.6...resolvo-v0.9.0) - 2025-04-14

### Added

- add type for `HintDependenciesAvailable` ([#123](https://github.com/prefix-dev/resolvo/pull/123))

### Other

- *(ci)* bump zgosalvez/github-actions-ensure-sha-pinned-actions ([#119](https://github.com/prefix-dev/resolvo/pull/119))
- *(ci)* bump MarcoIeni/release-plz-action from 0.5.100 to 0.5.104 ([#121](https://github.com/prefix-dev/resolvo/pull/121))
- *(ci)* bump prefix-dev/setup-pixi from 0.8.3 to 0.8.7 ([#122](https://github.com/prefix-dev/resolvo/pull/122))
- pin follow up ([#116](https://github.com/prefix-dev/resolvo/pull/116))
- pin github actions ([#115](https://github.com/prefix-dev/resolvo/pull/115))
- *(ci)* bump prefix-dev/setup-pixi from 0.8.1 to 0.8.3 ([#112](https://github.com/prefix-dev/resolvo/pull/112))
- Avoid panic in Itertools::format_with ([#108](https://github.com/prefix-dev/resolvo/pull/108))
- make the versions printed in the merge solvables unique ([#106](https://github.com/prefix-dev/resolvo/pull/106))
- *(ci)* bump prefix-dev/rattler-build-action from 0.2.25 to 0.2.26 ([#100](https://github.com/prefix-dev/resolvo/pull/100))
- simplify watchmap traversal ([#98](https://github.com/prefix-dev/resolvo/pull/98))

## [0.8.6](https://github.com/mamba-org/resolvo/compare/resolvo-v0.8.5...resolvo-v0.8.6) - 2025-01-08

### Other

- update all dependencies (#96)

## [0.8.5](https://github.com/mamba-org/resolvo/compare/resolvo-v0.8.4...resolvo-v0.8.5) - 2025-01-02

### Fixed

- issue where a union clause has no candidates (#93)

### Other

- reintroduce binary encoding of forbid multiple clauses (#91)
- reduce watchmap memory size (#92)
- *(ci)* bump prefix-dev/rattler-build-action from 0.2.19 to 0.2.25 (#89)
- *(ci)* bump prefix-dev/rattler-build-action from 0.2.18 to 0.2.19 (#82)

## [0.8.4](https://github.com/mamba-org/resolvo/compare/resolvo-v0.8.3...resolvo-v0.8.4) - 2024-11-05

### Fixed

- constraint formatting ([#80](https://github.com/mamba-org/resolvo/pull/80))

## [0.8.3](https://github.com/mamba-org/resolvo/compare/resolvo-v0.8.2...resolvo-v0.8.3) - 2024-11-01

### Fixed

- constraint at root can conflict ([#79](https://github.com/mamba-org/resolvo/pull/79))

### Other

- *(ci)* bump prefix-dev/rattler-build-action from 0.2.16 to 0.2.18 ([#78](https://github.com/mamba-org/resolvo/pull/78))
- *(ci)* bump prefix-dev/rattler-build-action from 0.2.15 to 0.2.16 ([#75](https://github.com/mamba-org/resolvo/pull/75))

## [0.8.2](https://github.com/mamba-org/resolvo/compare/resolvo-v0.8.1...resolvo-v0.8.2) - 2024-10-04

### Fixed

- add missing ord trait for NameId ([#73](https://github.com/mamba-org/resolvo/pull/73))

### Other

- *(ci)* bump prefix-dev/rattler-build-action from 0.2.14 to 0.2.15 ([#71](https://github.com/mamba-org/resolvo/pull/71))
- prepare cpp v0.2.0 ([#69](https://github.com/mamba-org/resolvo/pull/69))

## [0.8.1](https://github.com/mamba-org/resolvo/compare/resolvo-v0.8.0...resolvo-v0.8.1) - 2024-09-30

### Other

- implement a form of VSIDS ([#67](https://github.com/mamba-org/resolvo/pull/67))
- *(ci)* bump prefix-dev/rattler-build-action from 0.2.13 to 0.2.14 ([#65](https://github.com/mamba-org/resolvo/pull/65))
- visit fewer clauses during propagation ([#66](https://github.com/mamba-org/resolvo/pull/66))

## [0.8.0](https://github.com/mamba-org/resolvo/compare/resolvo-v0.7.0...resolvo-v0.8.0) - 2024-09-09

### Added

- [**breaking**] decide on explicit requirements first ([#61](https://github.com/mamba-org/resolvo/pull/61))
- add better timing notebook and measuring ([#64](https://github.com/mamba-org/resolvo/pull/64))
- *(solver)* [**breaking**] Make `Problem` use builder pattern ([#62](https://github.com/mamba-org/resolvo/pull/62))

## [0.7.0](https://github.com/mamba-org/resolvo/compare/resolvo-v0.6.2...resolvo-v0.7.0) - 2024-08-06

### Added
- *(solver)* [**breaking**] Solve for optional solvables in addition to the root solvable ([#54](https://github.com/mamba-org/resolvo/pull/54))
- [**breaking**] Version set unions as solvable requirements ([#56](https://github.com/mamba-org/resolvo/pull/56))

### Fixed
- Fix off-by-one error in `Mapping::serialize` ([#58](https://github.com/mamba-org/resolvo/pull/58))

### Other
- *(ci)* bump prefix-dev/rattler-build-action from 0.2.12 to 0.2.13 ([#59](https://github.com/mamba-org/resolvo/pull/59))
- *(ci)* bump prefix-dev/rattler-build-action from 0.2.11 to 0.2.12 ([#57](https://github.com/mamba-org/resolvo/pull/57))
- Add more tracing ([#55](https://github.com/mamba-org/resolvo/pull/55))
- *(ci)* bump prefix-dev/rattler-build-action from 0.2.10 to 0.2.11 ([#53](https://github.com/mamba-org/resolvo/pull/53))
- *(ci)* bump prefix-dev/rattler-build-action from 0.2.9 to 0.2.10 ([#51](https://github.com/mamba-org/resolvo/pull/51))

## [0.6.2](https://github.com/mamba-org/resolvo/compare/resolvo-v0.6.1...resolvo-v0.6.2) - 2024-06-11

### Added
- release-plz resolvo_cpp
- add rattler-build recipe ([#47](https://github.com/mamba-org/resolvo/pull/47))
- c++ bindings ([#41](https://github.com/mamba-org/resolvo/pull/41))

## [0.6.1](https://github.com/mamba-org/resolvo/compare/resolvo-v0.6.0...resolvo-v0.6.1) - 2024-06-10

### Added
- add `DependencySnapshot` ([#44](https://github.com/mamba-org/resolvo/pull/44))

### Fixed
- publish state of tool

## [0.6.0](https://github.com/mamba-org/resolvo/compare/v0.5.0...v0.6.0) - 2024-06-07

### Other
- remove `Pool` from API ([#40](https://github.com/mamba-org/resolvo/pull/40))

## [0.5.0](https://github.com/mamba-org/resolvo/compare/v0.4.1...v0.5.0) - 2024-06-03

### Added
- root constraints ([#38](https://github.com/mamba-org/resolvo/pull/38))

### Other
- small memory performance optimizations ([#35](https://github.com/mamba-org/resolvo/pull/35))

## [0.4.1](https://github.com/mamba-org/resolvo/compare/v0.4.0...v0.4.1) - 2024-05-22

### Added
- add release-plz ([#32](https://github.com/mamba-org/resolvo/pull/32))

### Fixed
- relax ord constraint ([#31](https://github.com/mamba-org/resolvo/pull/31))

### Other
- dependencies ([#33](https://github.com/mamba-org/resolvo/pull/33))
- add projects using resolvo
