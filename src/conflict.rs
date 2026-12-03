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
    Condition, ConditionId, ConditionalRequirement, DenseIndex, DependencyProvider, Interner,
    LogicalOperator, Requirement, SolvableId, SolverId, StringId, VariableId, VersionSetId,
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
        let mut requires_edges = HashSet::new();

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
                &Clause::Requires(package_id, condition, version_set_id) => {
                    let requirement = ConditionalRequirement {
                        condition: condition.map(|id| state.disjunctions[id]._condition),
                        requirement: version_set_id,
                    };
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
                        // DNF branches encode the same conditional requirement
                        // in separate clauses; the graph retains it only once.
                        if !requires_edges.insert((parent, requirement)) {
                            continue;
                        }
                        let package_node = Self::add_node(&mut graph, &mut nodes, parent);
                        if candidates.is_empty() {
                            tracing::trace!(
                                "{parent:?} requires {version_set_id:?}, which has no candidates"
                            );
                            graph.add_edge(
                                package_node,
                                unresolved_node,
                                ConflictEdge::Requires(requirement),
                            );
                        } else {
                            for &candidate_id in candidates {
                                tracing::trace!("{parent:?} requires {candidate_id:?}");

                                let candidate_node =
                                    Self::add_node(&mut graph, &mut nodes, candidate_id.into());
                                graph.add_edge(
                                    package_node,
                                    candidate_node,
                                    ConflictEdge::Requires(requirement),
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
                Clause::AnyOf(..) => {
                    // Helpers do not introduce dependencies of their own.
                    // Requires-gate implications are represented by the real
                    // parents of the gate's `Requires` clause above. Condition
                    // implications only activate a conditional requirement.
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

        // A versioned condition can mention a complement candidate only to
        // rule it out. It has no incoming requirement and is not an option
        // the user requested. Keep only the explanation reachable from root.
        let mut visited_nodes = HashSet::new();
        let mut bfs = Bfs::new(&graph, root_node);
        while let Some(nx) = bfs.next(&graph) {
            visited_nodes.insert(nx);
        }
        let unresolved_node = unresolved_node.filter(|node| visited_nodes.contains(node));
        // The root and unresolved node were allocated first, so retaining
        // them does not change their indices when later nodes are removed.
        graph.retain_nodes(|_, node| visited_nodes.contains(&node));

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
        let implications = solver
            .async_runtime
            .block_on(Implications::new(&graph, solver.provider()));
        DisplayUnsat::new(graph, solver.provider(), implications)
    }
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
    /// [`ConditionalRequirement`], enforced only when its condition holds.
    Requires(ConditionalRequirement),
    /// The target node is involved in a conflict, caused by `ConflictCause`
    Conflict(ConflictCause<S>),
}

impl<S> ConflictEdge<S> {
    fn try_requires(self) -> Option<ConditionalRequirement> {
        match self {
            ConflictEdge::Requires(match_spec_id) => Some(match_spec_id),
            ConflictEdge::Conflict(_) => None,
        }
    }

    fn requires(self) -> ConditionalRequirement {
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
    /// requirements are on, together with their activating conditions.
    fn missing_package_names(
        &self,
        interner: &impl Interner<SolvableId = S>,
        group: &[(NodeIndex, S)],
    ) -> Option<Vec<(String, Option<ConditionId>)>> {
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
                names.extend(
                    requirement
                        .requirement
                        .version_sets(interner)
                        .map(|version_set| {
                            let name = interner
                                .display_name(interner.version_set_name(version_set))
                                .to_string();
                            (name, requirement.condition)
                        }),
                );
            }
        }
        names.sort();
        names.dedup();
        Some(names)
    }

    fn get_installable_set(&self) -> HashSet<NodeIndex> {
        let mut installable = HashSet::new();

        // A package is installable if it is not ruled out by a lock or global
        // constraint, has no outgoing conflicts, and each dependency has at
        // least one installable option.

        // Algorithm: propagate installability bottom-up
        let mut dfs = DfsPostOrder::new(&self.graph, self.root_node);
        'outer_loop: while let Some(nx) = dfs.next(&self.graph) {
            if self.unresolved_node == Some(nx) {
                // The unresolved node isn't installable
                continue;
            }

            // Locks and root constraints apply regardless of which other
            // candidates are installed; ordinary incoming conflicts do not.
            let excluding_edges = self
                .graph
                .edges_directed(nx, Direction::Incoming)
                .any(|edge| match edge.weight() {
                    ConflictEdge::Conflict(ConflictCause::Excluded | ConflictCause::Locked(_)) => {
                        true
                    }
                    ConflictEdge::Conflict(ConflictCause::Constrains(_)) => {
                        edge.source() == self.root_node
                    }
                    ConflictEdge::Requires(_)
                    | ConflictEdge::Conflict(ConflictCause::ForbidMultipleInstances) => false,
                });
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

#[derive(Clone)]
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
    implications: Implications<I::NameId>,
    /// The graph node of each solvable in the conflict.
    node_of: HashMap<I::SolvableId, NodeIndex>,
    /// The candidates of the packages of which two versions would be needed.
    /// Any two of them with the same name cannot be installed together.
    forbid_members: HashSet<NodeIndex>,
    interner: &'i I,
}

impl<'i, I: Interner> DisplayUnsat<'i, I> {
    fn new(
        graph: ConflictGraph<I::SolvableId>,
        interner: &'i I,
        implications: Implications<I::NameId>,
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

        let forbid_members = graph
            .graph
            .edge_references()
            .filter(|e| {
                e.weight() == &ConflictEdge::Conflict(ConflictCause::ForbidMultipleInstances)
            })
            .flat_map(|e| [e.source(), e.target()])
            .collect();

        Self {
            graph,
            merged_candidates,
            installable_set,
            missing_set,
            ambiguous,
            implications,
            node_of,
            forbid_members,
            interner,
        }
    }

    /// The line for requirements that have no candidates. Several
    /// requirements come from merged candidates that each require one of
    /// them; all are on the same packages, so the first one stands for the
    /// rest.
    fn fmt_missing(&self, top_level: bool, requirements: &[ConditionalRequirement]) -> String {
        let Some(&first) = requirements.first() else {
            return String::new();
        };
        let mut req = first.display(self.interner).to_string();
        if requirements.len() > 1 {
            let names = first
                .requirement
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
        if top_level {
            format!("No candidates were found for {req}.")
        } else {
            format!("{req}, for which no candidates were found.")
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
    ) -> Option<Vec<Vec<ConditionalRequirement>>> {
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

        let mut by_names: Vec<(Vec<String>, Vec<ConditionalRequirement>)> = Vec::new();
        for requirement in per_candidate.into_iter().flatten().unique() {
            let names: Vec<String> = requirement
                .requirement
                .version_sets(self.interner)
                .map(|version_set| {
                    self.interner
                        .display_name(self.interner.version_set_name(version_set))
                        .to_string()
                })
                .sorted()
                .dedup()
                .collect();
            match by_names.iter_mut().find(|(existing, requirements)| {
                *existing == names && requirements[0].condition == requirement.condition
            }) {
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
    /// out. Conditional requirements participate only when the selected
    /// requests imply their activating conditions.
    fn fmt_requested_conflicts(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let graph = &self.graph.graph;
        let requested: Vec<ConditionalRequirement> = graph
            .edges(self.graph.root_node)
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .filter_map(|e| e.weight().try_requires())
            .unique()
            .collect();
        let implications = &self.implications;

        let mut conflicts: Vec<RequestedConflict> = Vec::new();
        for &blamed in &requested {
            let Some(options) = implications.options.get(&blamed.requirement) else {
                continue;
            };
            if options
                .iter()
                .any(|candidate| self.installable_set.contains(&candidate.0))
            {
                continue;
            }
            let ruled_out = |specs: &[ConditionalRequirement]| {
                let selected: Vec<_> = specs.iter().copied().chain([blamed]).collect();
                implications.ruled_out_given(&selected).is_none()
            };
            let mut others: Vec<_> = requested.iter().copied().filter(|&r| r != blamed).collect();
            if ruled_out(&[])
                || implications.ruled_out_given(&others).is_none()
                || !ruled_out(&others)
            {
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

    /// The requirement line that `parent` prints `requirement` on. Only one
    /// candidate of a merged group is printed, so the line belongs to the
    /// group.
    fn requirement_line(
        &self,
        parent: NodeIndex,
        requirement: ConditionalRequirement,
    ) -> RequirementLine<I::SolvableId> {
        let parent = match self.graph.graph[parent].solvable() {
            Some(solvable_id) => SolvableIdOrRoot::from(self.group_of(solvable_id).key.0),
            None => SolvableIdOrRoot::root(),
        };
        RequirementLine {
            parent,
            requirement,
        }
    }

    /// The requirement lines that bring in one of `partners` alongside a line
    /// printed at `path`. Every ancestor on the path is installed together
    /// with the line, and so is everything its other requirements bring in,
    /// so those are searched. Candidates that cannot be installed next to the
    /// path, other versions of a package on it, are not followed. When the
    /// path brings in no partner, every line that requires one is returned.
    fn conflicting_lines(
        &self,
        path: &[PathStep],
        own: &[I::SolvableId],
        partners: &HashSet<NodeIndex>,
    ) -> Vec<FoundLine<I::SolvableId>> {
        let graph = &self.graph.graph;
        let mut on_path: HashSet<I::SolvableId> = own.iter().copied().collect();
        for step in path {
            if let Some(solvable_id) = graph[step.ancestor].solvable() {
                on_path.extend(self.group_of(solvable_id).ids);
            }
        }
        let path_names: HashSet<I::NameId> = on_path
            .iter()
            .map(|&solvable_id| self.interner.solvable_name(solvable_id))
            .collect();
        let conflicts_with_path = |nx: NodeIndex| {
            graph[nx].solvable().is_some_and(|solvable_id| {
                !on_path.contains(&solvable_id)
                    && path_names.contains(&self.interner.solvable_name(solvable_id))
            })
        };

        let mut found: Vec<FoundLine<I::SolvableId>> = Vec::new();
        let add = |found: &mut Vec<FoundLine<I::SolvableId>>,
                   line,
                   via,
                   branch: Option<Vec<PathStep>>,
                   partner: NodeIndex| {
            let Some(solvable_id) = graph[partner].solvable() else {
                return;
            };
            match found
                .iter_mut()
                .find(|f| f.line == line && f.via == via && f.branch == branch)
            {
                Some(existing) => existing.partners.push(solvable_id),
                None => found.push(FoundLine {
                    line,
                    via,
                    branch,
                    partners: vec![solvable_id],
                }),
            }
        };
        let mut visited = HashSet::new();
        for (position, step) in path.iter().enumerate().rev() {
            let branch = Some(path[..=position].to_vec());
            // Nodes to search, each with the requirement of the ancestor it
            // was reached through.
            let mut queue: Vec<(NodeIndex, RequirementLine<I::SolvableId>)> = Vec::new();
            let mut visit = |e: EdgeReference<'_, ConflictEdge<I::SolvableId>>,
                             via: RequirementLine<I::SolvableId>,
                             queue: &mut Vec<_>| {
                let Some(requirement) = e.weight().try_requires() else {
                    return;
                };
                if partners.contains(&e.target()) {
                    add(
                        &mut found,
                        self.requirement_line(e.source(), requirement),
                        via,
                        branch.clone(),
                        e.target(),
                    );
                }
                if !conflicts_with_path(e.target()) && visited.insert(e.target()) {
                    queue.push((e.target(), via));
                }
            };
            for e in graph.edges(step.ancestor) {
                if let Some(requirement) = e.weight().try_requires()
                    && Some(requirement) != step.followed
                {
                    visit(
                        e,
                        self.requirement_line(step.ancestor, requirement),
                        &mut queue,
                    );
                }
            }
            while let Some((nx, via)) = queue.pop() {
                for e in graph.edges(nx) {
                    visit(e, via, &mut queue);
                }
            }
        }

        if found.is_empty() {
            for &partner in partners {
                for e in graph.edges_directed(partner, Direction::Incoming) {
                    if let Some(requirement) = e.weight().try_requires() {
                        let line = self.requirement_line(e.source(), requirement);
                        add(&mut found, line, line, None, partner);
                    }
                }
            }
        }
        found
    }

    /// The conflict line targets for `found`, naming either the requirement
    /// each line prints or the `partners` it brings in.
    fn conflict_targets(
        &self,
        found: Vec<FoundLine<I::SolvableId>>,
        naming: Naming,
    ) -> Vec<ConflictTarget<I::SolvableId>> {
        found
            .into_iter()
            .map(|found| {
                let (line_text, via_text) = match naming {
                    // The label leads to the line with its condition.
                    Naming::Requirements => (
                        found
                            .line
                            .requirement
                            .requirement
                            .display(self.interner)
                            .to_string(),
                        found
                            .via
                            .requirement
                            .requirement
                            .display(self.interner)
                            .to_string(),
                    ),
                    Naming::Versions => {
                        let partners: Vec<_> = found.partners.into_iter().unique().collect();
                        let versions = self.display_solvables(&partners);
                        (versions.clone(), versions)
                    }
                };
                ConflictTarget {
                    line: found.line,
                    line_text,
                    via: found.via,
                    via_text,
                    branch: found.branch,
                }
            })
            .collect()
    }

    fn fmt_graph(
        &self,
        f: &mut Formatter<'_>,
        top_level_edges: &[EdgeReference<'_, ConflictEdge<I::SolvableId>>],
        top_level_indent: bool,
        next_label: &mut usize,
    ) -> fmt::Result {
        pub enum DisplayOp {
            /// A requirement of the candidate at the end of the path.
            Requirement(ConditionalRequirement, Vec<EdgeIndex>, Vec<PathStep>),
            /// Requirements on the same packages that have no candidates,
            /// one from each of the merged candidates that require them.
            MissingRequirements(Vec<ConditionalRequirement>, Vec<PathStep>),
            Candidate(NodeIndex, Vec<PathStep>),
            /// A `constrains` of the candidate node on the version set.
            Constraint(NodeIndex, VersionSetId, ConstraintLine, Vec<PathStep>),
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
        let mut candidate_lines = HashMap::default();
        let mut lines: Vec<ReportLine<I::SolvableId>> = Vec::new();
        // Different builds often fail on exactly the same missing ranges.
        // Share their explanation, but not ranges or activating conditions
        // that merely happen to mention the same package.
        let mut missing_lines = HashMap::default();
        let mut missing_line = |mut line: ReportLine<I::SolvableId>,
                                mut requirements: Vec<ConditionalRequirement>,
                                at: usize| {
            requirements.sort_unstable();
            requirements.dedup();
            if let Some(&previous) = missing_lines.get(&requirements) {
                if requirements
                    .iter()
                    .all(|requirement| requirement.condition.is_none())
                {
                    let names = requirements
                        .iter()
                        .flat_map(|requirement| requirement.requirement.version_sets(self.interner))
                        .map(|version_set| {
                            self.interner
                                .display_name(self.interner.version_set_name(version_set))
                                .to_string()
                        })
                        .sorted()
                        .dedup()
                        .join(" or ");
                    line.text = format!("{names} (no candidates)");
                }
                line.ending = ReportEnding::References(vec![previous]);
            } else {
                missing_lines.insert(requirements, at);
            }
            line
        };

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
                    DisplayOp::Requirement(version_set_id, edges, Vec::new()),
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
            let indent = indenter.clone();

            match node {
                DisplayOp::Requirement(requirement, edges, path) => {
                    debug_assert!(!edges.is_empty());

                    let installable = edges.iter().any(|&e| {
                        let (_, target) = graph.edge_endpoints(e).unwrap();
                        installable_nodes.contains(&target)
                    });

                    let req = requirement.display(self.interner).to_string();

                    let (parent_nx, target_nx) = graph.edge_endpoints(edges[0]).unwrap();
                    let line = self.requirement_line(parent_nx, requirement);
                    // The candidates below this line are installed together
                    // with the parent and its ancestors.
                    let mut child_path = path;
                    child_path.push(PathStep {
                        ancestor: parent_nx,
                        followed: Some(requirement),
                    });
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
                    // A partially reported set of alternatives is not a chain,
                    // even when only one new candidate is printed below it.
                    let single_candidate = edges
                        .iter()
                        .map(|&edge| graph.edge_endpoints(edge).unwrap().1)
                        .filter(is_listed)
                        .filter_map(|nx| graph[nx].solvable())
                        .map(|solvable| self.group_of(solvable).key)
                        .unique()
                        .count()
                        == 1;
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
                        let text = if top_level {
                            format!("{req} {state} be installed")
                        } else {
                            format!("{req}, which {state} be installed")
                        };
                        let references = edges
                            .iter()
                            .map(|&edge| graph.edge_endpoints(edge).unwrap().1)
                            .filter(is_listed)
                            .filter_map(|nx| graph[nx].solvable())
                            .filter_map(|solvable| candidate_lines.get(&solvable).copied())
                            .sorted()
                            .dedup()
                            .collect();
                        let mut report = ReportLine::requirement(indent, child_path, line, text);
                        report.ending = ReportEnding::References(references);
                        lines.push(report);
                    } else if missing {
                        let text = self.fmt_missing(top_level, &[requirement]);
                        lines.push(missing_line(
                            ReportLine::requirement(indent, child_path, line, text),
                            vec![requirement],
                            lines.len(),
                        ));
                    } else if installable {
                        let description = if edges.iter().any(|&edge| {
                            let (_, target) = graph
                                .edge_endpoints(edge)
                                .expect("requirement edges belong to the conflict graph");
                            is_listed(&target) && !installable_nodes.contains(&target)
                        }) {
                            "has the following options"
                        } else {
                            "can be installed with any of the following options"
                        };
                        let text = if top_level {
                            format!("{req} {description}:")
                        } else {
                            format!("{req}, which {description}:")
                        };
                        lines.push(ReportLine::requirement(
                            indent,
                            child_path.clone(),
                            line,
                            text,
                        ));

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
                            .map(|nx| {
                                (
                                    DisplayOp::Candidate(nx, child_path.clone()),
                                    indenter.push_level(),
                                )
                            })
                            .collect();
                        if let Some((_, first)) = children.first_mut() {
                            first.set_last();
                        }
                        if single_candidate
                            && children.len() == 1
                            && let Some(line) = lines.last_mut()
                        {
                            line.ending = ReportEnding::Child(format!("{req} → "));
                        }
                        stack.extend(children);
                    } else {
                        // Package cannot be installed (the conflicting requirement is further down
                        // the tree)
                        let text = if top_level {
                            format!(
                                "{req} cannot be installed because there are no viable options:"
                            )
                        } else {
                            format!(
                                "{req}, which cannot be installed because there are no viable options:"
                            )
                        };
                        lines.push(ReportLine::requirement(
                            indent,
                            child_path.clone(),
                            line,
                            text,
                        ));

                        let candidates = edges.iter().map(|&e| graph.edge_endpoints(e).unwrap().1);
                        let mut children: Vec<_> = self
                            .unreported_candidates(candidates, &reported)
                            .into_iter()
                            .map(|nx| {
                                (
                                    DisplayOp::Candidate(nx, child_path.clone()),
                                    indenter.push_level(),
                                )
                            })
                            .collect();
                        if let Some((_, first)) = children.first_mut() {
                            first.set_last();
                        }
                        if single_candidate
                            && children.len() == 1
                            && let Some(line) = lines.last_mut()
                        {
                            line.ending = ReportEnding::Child(format!("{req} → "));
                        }
                        stack.extend(children);
                    }
                }
                DisplayOp::MissingRequirements(requirements, path) => {
                    lines.push(missing_line(
                        ReportLine::text(indent, path, self.fmt_missing(top_level, &requirements)),
                        requirements,
                        lines.len(),
                    ));
                }
                DisplayOp::Constraint(candidate, version_set_id, line, path) => {
                    let name = self
                        .interner
                        .display_name(self.interner.version_set_name(version_set_id));
                    let version_set = self.interner.display_version_set(version_set_id);
                    let prefix = match line {
                        ConstraintLine::AfterRequirements => "and constrain ",
                        ConstraintLine::OnlyConstraints => "",
                    };
                    // The candidates this constraint rules out.
                    let excluded: HashSet<NodeIndex> = graph
                        .edges(candidate)
                        .filter(|e| {
                            e.weight()
                                == &ConflictEdge::Conflict(ConflictCause::Constrains(
                                    version_set_id,
                                ))
                        })
                        .map(|e| e.target())
                        .collect();
                    let own = graph[candidate]
                        .solvable()
                        .map(|s| self.group_of(s).ids)
                        .unwrap_or_default();
                    // A constraint is a range, so the versions it rules out
                    // say more than the requirement that brought them in.
                    let conflicts_with = self.conflict_targets(
                        self.conflicting_lines(&path, &own, &excluded),
                        Naming::Versions,
                    );
                    if conflicts_with.is_empty() {
                        lines.push(ReportLine::text(
                            indent,
                            path,
                            format!(
                                "{prefix}{name} {version_set}, which conflicts with any installable versions previously reported"
                            ),
                        ));
                    } else {
                        lines.push(ReportLine::conflict(
                            indent,
                            path,
                            format!("{prefix}{name} {version_set}, which conflicts with "),
                            conflicts_with,
                        ));
                    }
                }
                DisplayOp::Candidate(candidate, path) => {
                    let Some(group) = graph[candidate].solvable().map(|s| self.group_of(s)) else {
                        lines.push(ReportLine::text(indent, path, "<root>".to_string()));
                        continue;
                    };

                    // A sibling's subtree printed this candidate after the
                    // siblings were laid out. Refer back to it rather than
                    // skipping the line, which would leave the branch open.
                    if !reported.insert(SolvableIdOrRoot::from(group.key.0)) {
                        let mut line =
                            ReportLine::text(indent, path, self.display_solvables(&group.ids));
                        line.ending = ReportEnding::References(
                            candidate_lines
                                .get(&group.key.0)
                                .copied()
                                .into_iter()
                                .collect(),
                        );
                        lines.push(line);
                        continue;
                    }
                    reported.extend(group.ids.iter().copied().map(SolvableIdOrRoot::from));
                    candidate_lines
                        .extend(group.ids.iter().map(|&solvable| (solvable, lines.len())));
                    let version = self.display_solvables(&group.ids);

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
                    // Whether this candidate is blamed for needing a second
                    // version of its package.
                    let conflicts_with_version = graph.edges(candidate).any(|e| {
                        e.weight()
                            == &ConflictEdge::Conflict(ConflictCause::ForbidMultipleInstances)
                    });
                    let is_leaf = graph.edges(candidate).next().is_none();

                    if let Some(excluded_reason) = excluded {
                        lines.push(ReportLine::text(
                            indent,
                            path,
                            format!(
                                "{version} is excluded because {reason}",
                                reason = self.interner.display_string(excluded_reason),
                            ),
                        ));
                    } else if is_leaf {
                        lines.push(ReportLine::text(indent, path, version));
                    } else if conflicts_with_version {
                        // Name the requirements that bring in another version
                        // of the package on this branch of the tree, rather
                        // than the version the blame was settled on, which
                        // another branch may require.
                        let name = self.interner.solvable_name(group.key.0);
                        let partners: HashSet<NodeIndex> = self
                            .forbid_members
                            .iter()
                            .copied()
                            .filter(|&nx| {
                                graph[nx].solvable().is_some_and(|other| {
                                    self.interner.solvable_name(other) == name
                                        && self.group_of(other).key != group.key
                                })
                            })
                            .collect();
                        let conflicts_with = self.conflict_targets(
                            self.conflicting_lines(&path, &group.ids, &partners),
                            Naming::Requirements,
                        );
                        lines.push(ReportLine::conflict(
                            indent,
                            path,
                            format!("{version}, which conflicts with "),
                            conflicts_with,
                        ));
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
                        let mut own_path = path.clone();
                        own_path.push(PathStep {
                            ancestor: candidate,
                            followed: None,
                        });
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
                                        own_path.clone(),
                                    ),
                                    indenter.push_level(),
                                )
                            });
                        let requirements: Vec<_> = match self
                            .merged_missing_requirements(&group.ids)
                        {
                            Some(missing) => missing
                                .into_iter()
                                .map(|requirements| {
                                    (
                                        DisplayOp::MissingRequirements(
                                            requirements,
                                            own_path.clone(),
                                        ),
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
                                        DisplayOp::Requirement(requirement, edges, path.clone()),
                                        indenter.push_level(),
                                    )
                                })
                                .collect(),
                        };

                        let text = match constraint_line {
                            ConstraintLine::AfterRequirements => format!("{version} would require"),
                            ConstraintLine::OnlyConstraints => format!("{version} would constrain"),
                        };
                        lines.push(ReportLine::text(indent, path, text));

                        // The stack prints the last element first: constraints
                        // go first in the vector so they print after the
                        // requirements.
                        let mut children: Vec<_> = constraints.chain(requirements).collect();
                        if !children.is_empty() {
                            children[0].1.set_last();
                        }
                        if children.len() == 1
                            && let Some(line) = lines.last_mut()
                        {
                            let verb = match constraint_line {
                                ConstraintLine::AfterRequirements => "requires",
                                ConstraintLine::OnlyConstraints => "constrains",
                            };
                            line.ending = ReportEnding::Child(format!("{version} {verb} "));
                        }
                        stack.extend(children);
                    }
                }
            }
        }

        write_labelled(f, &lines, next_label)
    }
}

/// An ancestor of a line in the report, and the requirement the branch to the
/// line follows from it. `None` when the line belongs to the ancestor itself,
/// such as its constraints, so all of its requirements hold next to it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct PathStep {
    ancestor: NodeIndex,
    followed: Option<ConditionalRequirement>,
}

/// The requirement of a candidate group, or of the root. It is printed once
/// in full and may be referred back to on other branches.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct RequirementLine<S> {
    parent: SolvableIdOrRoot<S>,
    requirement: ConditionalRequirement,
}

/// What a conflict line names for the lines it points at.
#[derive(Clone, Copy)]
enum Naming {
    /// The requirement each line prints.
    Requirements,
    /// The versions each line brings in that conflict.
    Versions,
}

/// A requirement line found by [`DisplayUnsat::conflicting_lines`].
struct FoundLine<S> {
    /// The requirement that brings in the conflicting versions.
    line: RequirementLine<S>,
    /// The requirement of the ancestor on the path that `line` was reached
    /// through. When the ancestor refers back to the subtree that holds
    /// `line`, the conflict points at this line instead.
    via: RequirementLine<S>,
    /// The path up to that ancestor; `None` when the line may be anywhere in
    /// the report.
    branch: Option<Vec<PathStep>>,
    /// The conflicting versions that `line` brings in.
    partners: Vec<S>,
}

/// A requirement line a conflict line points at, with how to name it.
struct ConflictTarget<S> {
    line: RequirementLine<S>,
    line_text: String,
    via: RequirementLine<S>,
    via_text: String,
    branch: Option<Vec<PathStep>>,
}

impl<S: SolverId> ConflictTarget<S> {
    /// Whether `line` is printed below the ancestor this target was found
    /// through, on another of its requirements than the path to the conflict.
    fn on_branch(&self, line: &ReportLine<S>) -> bool {
        let Some(branch) = &self.branch else {
            return true;
        };
        let Some((last, prefix)) = branch.split_last() else {
            return false;
        };
        line.path.len() > prefix.len()
            && line.path[..prefix.len()] == *prefix
            && line.path[prefix.len()].ancestor == last.ancestor
            && line.path[prefix.len()].followed != last.followed
    }

    /// The printed line this target names, and the text to name it with:
    /// the line on its own branch, or the line on that branch that refers
    /// back to the subtree holding it, or else its first printing.
    fn resolve(&self, lines: &[ReportLine<S>]) -> (String, Option<usize>) {
        let find = |requirement: RequirementLine<S>, on_branch: bool| {
            lines.iter().position(|line| {
                line.requirement == Some(requirement) && (!on_branch || self.on_branch(line))
            })
        };
        if let Some(at) = find(self.line, true) {
            (self.line_text.clone(), Some(at))
        } else if let Some(at) = find(self.via, true) {
            (self.via_text.clone(), Some(at))
        } else {
            (self.line_text.clone(), find(self.line, false))
        }
    }
}

/// A line of the report. Lines are laid out before they are written, so the
/// requirement lines that conflict lines point at can be labelled in the
/// order they are printed.
struct ReportLine<S> {
    indent: Indenter,
    /// The ancestors of the line. For a requirement line this ends with its
    /// parent, for a candidate line with the requirement above it.
    path: Vec<PathStep>,
    /// The requirement line this is, which gets a label when a conflict
    /// line points at it.
    requirement: Option<RequirementLine<S>>,
    text: String,
    ending: ReportEnding<S>,
}

/// How a line continues after its text, or a shorter prefix when its only
/// child can be printed inline. References use uncompressed line indices so
/// labels still identify the exact requirement or candidate inside a chain.
enum ReportEnding<S> {
    End,
    Child(String),
    References(Vec<usize>),
    Conflicts(Vec<ConflictTarget<S>>),
}

impl<S> ReportLine<S> {
    fn text(indent: Indenter, path: Vec<PathStep>, text: String) -> Self {
        Self {
            indent,
            path,
            requirement: None,
            text,
            ending: ReportEnding::End,
        }
    }

    fn requirement(
        indent: Indenter,
        path: Vec<PathStep>,
        requirement: RequirementLine<S>,
        text: String,
    ) -> Self {
        Self {
            requirement: Some(requirement),
            ..Self::text(indent, path, text)
        }
    }

    fn conflict(
        indent: Indenter,
        path: Vec<PathStep>,
        text: String,
        conflicts_with: Vec<ConflictTarget<S>>,
    ) -> Self {
        Self {
            ending: ReportEnding::Conflicts(conflicts_with),
            ..Self::text(indent, path, text)
        }
    }
}

/// Writes labelled explanations and folds single-child chains onto one line
/// when they fit within 120 columns. Branches and long chains retain their
/// tree structure; no requirement, condition or alternative is removed.
fn write_labelled<S: SolverId>(
    f: &mut Formatter<'_>,
    lines: &[ReportLine<S>],
    next_label: &mut usize,
) -> fmt::Result {
    // The lines each conflict line points at, in print order. Of the ones
    // that read the same, only the first is named.
    let targets: Vec<Vec<(String, Option<usize>)>> = lines
        .iter()
        .map(|line| match &line.ending {
            ReportEnding::Conflicts(conflicts) => conflicts
                .iter()
                .map(|target| target.resolve(lines))
                .sorted_by_key(|(_, at)| at.unwrap_or(usize::MAX))
                .unique_by(|(text, _)| text.clone())
                .collect(),
            ReportEnding::References(references) => references
                .iter()
                .map(|&at| (String::new(), Some(at)))
                .collect(),
            ReportEnding::End | ReportEnding::Child(_) => Vec::new(),
        })
        .collect();
    let labels: HashMap<usize, usize> = targets
        .iter()
        .flatten()
        .filter_map(|(_, at)| *at)
        .sorted()
        .dedup()
        .enumerate()
        .map(|(label, at)| (at, *next_label + label))
        .collect();
    *next_label += labels.len();

    let rendered: Vec<String> = lines
        .iter()
        .zip(&targets)
        .enumerate()
        .map(|(at, (line, targets))| {
            let targets = targets
                .iter()
                .map(|(text, at)| match at.and_then(|at| labels.get(&at)) {
                    Some(&label) if text.is_empty() => format!("({})", label_for(label)),
                    Some(&label) => format!("{text} ({})", label_for(label)),
                    None => text.clone(),
                })
                .collect::<Vec<_>>();
            let mut text = match labels.get(&at) {
                Some(&label) => format!("({}) {}", label_for(label), line.text),
                None => line.text.clone(),
            };
            match &line.ending {
                ReportEnding::References(_) => text.push_str("; see "),
                ReportEnding::End | ReportEnding::Child(_) | ReportEnding::Conflicts(_) => {}
            }
            match targets.as_slice() {
                [] => {}
                [one] => text.push_str(one),
                [rest @ .., last] => text.push_str(&format!("{} and {last}", rest.join(", "))),
            }
            text
        })
        .collect();

    let mut collapsed_levels = Vec::new();
    let mut inline = false;
    let mut width = 0;
    for (at, line) in lines.iter().enumerate() {
        let level = line.indent.levels.len() - 1;
        collapsed_levels.retain(|&collapsed| collapsed < level);
        if inline {
            collapsed_levels.push(level);
        } else {
            let mut indent = line.indent.clone();
            indent.levels = indent
                .levels
                .into_iter()
                .enumerate()
                .filter_map(|(level, order)| (!collapsed_levels.contains(&level)).then_some(order))
                .collect();
            let indent = indent.get_indent();
            width = indent.chars().count();
            write!(f, "{indent}")?;
        }
        inline = false;
        if let ReportEnding::Child(prefix) = &line.ending
            && let Some(child) = rendered.get(at + 1)
        {
            let prefix = match labels.get(&at) {
                Some(&label) => format!("({}) {prefix}", label_for(label)),
                None => prefix.clone(),
            };
            if width + prefix.chars().count() + child.chars().count() <= 120 {
                write!(f, "{prefix}")?;
                width += prefix.chars().count();
                inline = true;
            }
        }
        if !inline {
            writeln!(f, "{}", rendered[at])?;
        }
    }
    Ok(())
}

/// The `index`th label: `A`, `B`, .., `Z`, `AA`, `AB`, ..
fn label_for(index: usize) -> String {
    let mut label = String::new();
    let mut index = index;
    loop {
        label.insert(0, char::from(b'A' + (index % 26) as u8));
        if index < 26 {
            return label;
        }
        index = index / 26 - 1;
    }
}

/// A requested requirement that cannot be installed, with a smallest set of
/// other requested requirements that rules out all of its candidates.
struct RequestedConflict {
    blamed: ConditionalRequirement,
    ruled_out_by: Vec<ConditionalRequirement>,
}

impl RequestedConflict {
    /// Every requirement the conflict involves, in a fixed order.
    fn involved(&self) -> Vec<ConditionalRequirement> {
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
    requires: HashMap<Candidate, Vec<ConditionalRequirement>>,
    /// The condition expressions and their matching candidates in this graph.
    conditions: HashMap<ConditionId, Condition>,
    condition_matches: HashMap<VersionSetId, HashSet<Candidate>>,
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
    async fn new<I: DependencyProvider<NameId = N>>(
        graph: &ConflictGraph<I::SolvableId>,
        interner: &I,
    ) -> Self {
        let mut options: HashMap<Requirement, Vec<Candidate>> = HashMap::default();
        let mut requires: HashMap<Candidate, Vec<ConditionalRequirement>> = HashMap::default();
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
                    let targets = options.entry(requirement.requirement).or_default();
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
        let mut conditions = HashMap::default();
        let mut condition_matches = HashMap::default();
        let mut pending: Vec<_> = graph
            .graph
            .edge_weights()
            .filter_map(|edge| {
                edge.try_requires()
                    .and_then(|requirement| requirement.condition)
            })
            .collect();
        while let Some(id) = pending.pop() {
            if conditions.contains_key(&id) {
                continue;
            }
            let condition = interner.resolve_condition(id);
            match condition {
                Condition::Requirement(version_set) => {
                    // Filter only known graph candidates: formatting must not
                    // fetch packages from inactive branches of a condition.
                    let package = interner.version_set_name(version_set);
                    let solvables: Vec<_> = graph
                        .graph
                        .node_weights()
                        .filter_map(|node| node.solvable())
                        .filter(|&solvable| interner.solvable_name(solvable) == package)
                        .collect();
                    let matching: HashSet<_> = interner
                        .filter_candidates(&solvables, version_set, false)
                        .await
                        .into_iter()
                        .collect();
                    condition_matches.insert(
                        version_set,
                        graph
                            .graph
                            .node_indices()
                            .filter(|&node| {
                                graph.graph[node]
                                    .solvable()
                                    .is_some_and(|solvable| matching.contains(&solvable))
                            })
                            .map(Candidate)
                            .collect(),
                    );
                }
                Condition::Binary(LogicalOperator::And | LogicalOperator::Or, left, right) => {
                    pending.extend([left, right]);
                }
            }
            conditions.insert(id, condition);
        }
        Self {
            options,
            requirement_names,
            requires,
            conditions,
            condition_matches,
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
    fn ruled_out_given(&self, specs: &[ConditionalRequirement]) -> Option<HashSet<Candidate>> {
        let mut ruled_out = self.always_ruled_out.clone();
        let mut installed_from: Vec<HashSet<Candidate>> = Vec::new();
        loop {
            for from in &mut installed_from {
                from.retain(|candidate| !ruled_out.contains(candidate));
            }
            let mut memo = HashMap::default();
            let implied: Vec<_> = specs
                .iter()
                .filter(|spec| self.condition_holds(spec.condition, &installed_from, None))
                .flat_map(|&spec| {
                    self.implied(
                        spec.requirement,
                        &ruled_out,
                        &installed_from,
                        &mut memo,
                        &mut Vec::new(),
                    )
                    .into_values()
                })
                .collect();
            // Facts remain valid as more conditions activate. Keep earlier,
            // possibly stronger candidate sets as well as newly implied ones.
            let mut changed = false;
            for from in implied {
                if !installed_from.contains(&from) {
                    installed_from.push(from);
                    changed = true;
                }
            }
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
            if newly_ruled_out.is_empty() && !changed {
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

    /// A condition must hold for every remaining alternative in a required
    /// set, not just one possible installation. `candidate` additionally
    /// assumes that candidate is installed while exploring its dependencies.
    fn condition_holds(
        &self,
        condition: Option<ConditionId>,
        installed_from: &[HashSet<Candidate>],
        candidate: Option<Candidate>,
    ) -> bool {
        let Some(condition) = condition else {
            return true;
        };
        match self.conditions[&condition] {
            Condition::Requirement(version_set) => {
                let matching = &self.condition_matches[&version_set];
                candidate.is_some_and(|candidate| matching.contains(&candidate))
                    || installed_from.iter().any(|from| from.is_subset(matching))
            }
            Condition::Binary(LogicalOperator::And, left, right) => {
                self.condition_holds(Some(left), installed_from, candidate)
                    && self.condition_holds(Some(right), installed_from, candidate)
            }
            Condition::Binary(LogicalOperator::Or, left, right) => {
                self.condition_holds(Some(left), installed_from, candidate)
                    || self.condition_holds(Some(right), installed_from, candidate)
            }
        }
    }

    fn is_ruled_out(
        &self,
        candidate: Candidate,
        ruled_out: &HashSet<Candidate>,
        installed_from: &[HashSet<Candidate>],
    ) -> bool {
        // A requirement without an installable candidate.
        let unsatisfiable_requirement = self.requires.get(&candidate).is_some_and(|requirements| {
            requirements.iter().any(|&requirement| {
                self.condition_holds(requirement.condition, installed_from, Some(candidate))
                    && self.viable(requirement.requirement, ruled_out).is_empty()
            })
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
        installed_from: &[HashSet<Candidate>],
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
                if !self.condition_holds(required.condition, installed_from, Some(candidate)) {
                    continue;
                }
                for (key, options) in self.implied(
                    required.requirement,
                    ruled_out,
                    installed_from,
                    memo,
                    visiting,
                ) {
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
        let mut next_label = 0;
        let (top_level_missing, top_level_conflicts): (Vec<_>, _) = self
            .graph
            .graph
            .edges(self.graph.root_node)
            .partition(|e| self.missing_set.contains(&e.target()));

        if !top_level_missing.is_empty() {
            self.fmt_graph(f, &top_level_missing, false, &mut next_label)?;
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
            self.fmt_graph(f, &top_level_conflicts, true, &mut next_label)?;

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
    fn test_labels_continue_past_the_alphabet() {
        assert_eq!(label_for(0), "A");
        assert_eq!(label_for(25), "Z");
        assert_eq!(label_for(26), "AA");
        assert_eq!(label_for(51), "AZ");
        assert_eq!(label_for(52), "BA");
        assert_eq!(label_for(701), "ZZ");
        assert_eq!(label_for(702), "AAA");
    }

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
