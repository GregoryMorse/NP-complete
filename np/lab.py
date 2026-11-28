"""Shared native solver and independent-oracle interfaces for the atlas.

Enumeration counts full witnesses under each model's explicit convention.
No registry routing or conversion to SAT occurs in this dispatcher.
"""

from .model import CNF
from .graphs import Graph, cycles, brute_cycles
from .tsp import TSP, tours, brute_tours
from .rubin import HamiltonianPath, paths, brute_paths
from .classic import BinaryILP, VertexSubset, ExactCover, native_models, brute_witnesses
from .set_cover import BoundedSetSystem
from .families.models import Profile, Coloring, STPath


def relation_ids(problem):
    """Admissible IDs for this precise witness relation, including CNF inclusion."""
    from .families.boolean import TripleFormula, CircuitSAT
    from .families.linear import PseudoBoolean
    from .families.quadratic import QUBO
    from .families.csp import FiniteCSP
    from .families.color_lists import ListColoring3, Precoloring3
    from .families.graph_maps import GraphMapping
    from .families.partitions import CliquePartition
    from .families.walks import LongestWalk
    if isinstance(problem,LongestWalk):
        return frozenset((problem.kind,))
    if isinstance(problem,CliquePartition):
        return frozenset((problem.kind,))

    from .families.set_matching import SetPacking, ExactThreeCover, ThreeMatching, PerfectThreeMatching
    if isinstance(problem, (SetPacking, ExactThreeCover, ThreeMatching, PerfectThreeMatching)):
        return frozenset((problem.kind,))

    from .families.deletions import GraphDeletion
    if isinstance(problem,GraphDeletion):
        return frozenset((problem.kind,))

    if isinstance(problem, ListColoring3):
        return frozenset(("list-3-coloring",))
    if isinstance(problem, Precoloring3):
        return frozenset(("precoloring-extension-3",))
    if isinstance(problem, GraphMapping):
        return frozenset((problem.kind,))

    if isinstance(problem, PseudoBoolean):
        return frozenset(("pseudo-boolean-sat",))
    if isinstance(problem, QUBO):
        return frozenset(("qubo-threshold",))
    if isinstance(problem, FiniteCSP):
        return frozenset((problem.kind,))
    if isinstance(problem, TripleFormula):
        return frozenset((problem.kind,))
    if isinstance(problem, CircuitSAT):
        return frozenset(("circuit-sat",))
    if isinstance(problem, CNF):
        return frozenset(("sat", "3sat") if problem.is_3cnf else ("sat",))
    if isinstance(problem, Graph):
        return frozenset(
            (
                "directed-hamiltonian-cycle"
                if problem.directed
                else "undirected-hamiltonian-cycle",
            )
        )
    if isinstance(problem, HamiltonianPath):
        return frozenset(
            (
                "directed-hamiltonian-path"
                if problem.graph.directed
                else "undirected-hamiltonian-path",
            )
        )
    if isinstance(problem, (Coloring, VertexSubset, BoundedSetSystem)):
        return frozenset((problem.kind,))
    from .families import models as d

    names = {
        TSP: "tsp",
        BinaryILP: "binary-ilp",
        ExactCover: "exact-cover",
        d.SubsetSum: "subset-sum",
        d.Knapsack: "knapsack",
        d.Partition: "partition",
        d.MaxCut: "max-cut",
        d.MaxSAT: "maxsat",
        d.WeightedMaxSAT: "weighted-partial-maxsat",
        STPath: "st-directed-hamiltonian-path",
        d.SteinerTree: "steiner-tree",
        d.DominatingSet: "dominating-set",
    }
    identifier = names.get(type(problem))
    if identifier is None:
        raise TypeError("unknown witness relation")
    return frozenset((identifier,))


def models(problem):
    if isinstance(problem, CNF):
        from .solvers import models as cnf_models

        return cnf_models(problem)
    if isinstance(problem, Graph):
        return cycles(problem)
    if isinstance(problem, TSP):
        return tours(problem)
    if isinstance(problem, HamiltonianPath):
        return paths(problem)
    if isinstance(problem, BoundedSetSystem):
        from .set_cover import models as set_models

        return set_models(problem)
    if isinstance(problem, Profile):
        from .families.dispatch import models as domain_models

        return domain_models(problem)
    if isinstance(problem, (BinaryILP, VertexSubset, ExactCover)):
        return native_models(problem)
    raise TypeError("no registered native witness relation for this model")


def solve(problem):
    """One witness, or None; the empty tuple is a valid witness."""
    return next(models(problem), None)


def count(problem):
    if isinstance(problem, CNF):
        from .solvers import count_models

        return count_models(problem)
    if isinstance(problem, BoundedSetSystem):
        from .set_cover import count as set_count

        return set_count(problem)
    if isinstance(problem, Profile):
        from .families.dispatch import count as domain_count

        return domain_count(problem)
    if isinstance(problem, (BinaryILP, VertexSubset, ExactCover)):
        from .classic import count as classic_count
        return classic_count(problem)
    return sum(1 for _ in models(problem))


def oracle_models(
    problem, *, max_boolean_bits=20, max_vertices=9, max_color_assignments=1_000_000
):
    """Independent exhaustive oracle with explicit exponential-work caps."""
    from .families.walks import LongestWalk,oracle_work as walk_work,brute as walk_brute
    if isinstance(problem,LongestWalk):
        if problem.graph.nvertices>max_vertices or walk_work(problem,max_color_assignments)>max_color_assignments:
            raise ValueError('simple-walk oracle cap exceeded')
        return walk_brute(problem)
    from .families.partitions import CliquePartition,oracle_work as partition_work,brute as partition_brute
    if isinstance(problem,CliquePartition):
        if partition_work(problem,max_color_assignments)>max_color_assignments:
            raise ValueError('partition oracle cap exceeded')
        return partition_brute(problem)
    if isinstance(problem, Graph):
        return brute_cycles(problem, max_vertices=max_vertices)
    if isinstance(problem, (TSP, HamiltonianPath, STPath)):
        n = problem.nvertices if isinstance(problem, TSP) else problem.graph.nvertices
        if n > max_vertices:
            raise ValueError("permutation oracle cap exceeded")
        if isinstance(problem, STPath):
            from .families.dispatch import brute

            return brute(problem)
        return (
            brute_tours(problem)
            if isinstance(problem, TSP)
            else brute_paths(problem, max_vertices=max_vertices)
        )
    from .families.deletions import GraphDeletion,oracle_work as deletion_work,brute as deletion_brute
    if isinstance(problem,GraphDeletion):
        if deletion_work(problem,max_color_assignments)>max_color_assignments:
            raise ValueError('deletion oracle cap exceeded')
        return deletion_brute(problem)
    from .families.csp import FiniteCSP
    from .families.graph_maps import GraphMapping
    from .families.color_lists import ListColoring3, Precoloring3
    from .families.set_matching import ExactThreeCover, exact_three_oracle
    if isinstance(problem, ExactThreeCover):
        from math import comb
        q=problem.universe//3
        work=comb(len(problem.sets),q) if q<=len(problem.sets) else 0
        if work>max_color_assignments:
            raise ValueError("X3C oracle cap exceeded")
        return exact_three_oracle(problem)
    from .families.set_matching import MatchingRelation, matching_oracle, oracle_work
    if isinstance(problem, MatchingRelation):
        t=len(problem.triples)
        if t<=max_boolean_bits:
            work=1<<t
            return matching_oracle(problem) if oracle_work(problem,work)<=work else brute_witnesses(problem)
        if oracle_work(problem,max_color_assignments)>max_color_assignments:
            raise ValueError("matching oracle cap exceeded")
        return matching_oracle(problem)
    if isinstance(problem, GraphMapping):
        from math import perm
        n,h=problem.pattern.nvertices,problem.host.nvertices
        work=(perm(h,n) if n<=h else 0) if problem.injective else h**n
        if work>max_color_assignments:
            raise ValueError("graph mapping oracle cap exceeded")
    elif isinstance(problem, (ListColoring3,Precoloring3)):
        if 3**problem.graph.nvertices>max_color_assignments:
            raise ValueError("three-color oracle cap exceeded")
    elif isinstance(problem, FiniteCSP):
        work = 1
        for d in problem.domains:
            work *= len(d)
        if work > max_color_assignments:
            raise ValueError("finite-domain oracle cap exceeded")
    elif isinstance(problem, Coloring):
        if problem.colors**problem.graph.nvertices > max_color_assignments:
            raise ValueError("color oracle cap exceeded")
    elif problem.parameters["witness_bits"] > max_boolean_bits:
        raise ValueError("Boolean oracle cap exceeded")
    if isinstance(problem, CNF):
        from .oracles import brute_models

        return brute_models(problem)
    if isinstance(problem, Profile):
        from .families.dispatch import brute

        return brute(problem)
    return brute_witnesses(problem)
