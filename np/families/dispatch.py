"""Native model dispatch and independent finite enumeration."""

from itertools import product, permutations
from np.rubin import HamiltonianPath, paths
from .numeric import SubsetSum, Knapsack, Partition, numeric_models
from .maxsat import MaxSAT, WeightedMaxSAT, maxsat_models
from .coloring import Coloring, coloring_models
from .cuts import MaxCut, cut_models
from .steiner import SteinerTree, steiner_models
from .domination import DominatingSet, dominating_models
from .paths import STPath
from .linear import PseudoBoolean
from .quadratic import QUBO
from .csp import FiniteCSP
from .color_lists import ListColoring3, Precoloring3
from .graph_maps import GraphMapping
from .deletions import GraphDeletion
from .partitions import CliquePartition
from .walks import LongestWalk
from .set_matching import SetPacking, ExactThreeCover, ThreeMatching, PerfectThreeMatching


from .boolean import (
    TripleFormula,
    CircuitSAT,
    triple_models,
    triple_count,
    circuit_models,
    circuit_count,
)


def models(p):
    if isinstance(p,LongestWalk):
        from .walks import models as walk_models
        return walk_models(p)
    if isinstance(p,CliquePartition):
        from .partitions import models as partition_models
        return partition_models(p)
    if isinstance(p,GraphDeletion):
        from .deletions import models as deletion_models
        return deletion_models(p)
    if isinstance(p, (SetPacking, ExactThreeCover, ThreeMatching, PerfectThreeMatching)):
        from .set_matching import models as set_matching_models
        return set_matching_models(p)
    if isinstance(p, (ListColoring3, Precoloring3)):
        from .color_lists import models as color_list_models
        return color_list_models(p)
    if isinstance(p, GraphMapping):
        from .graph_maps import models as mapping_models
        return mapping_models(p)
    if isinstance(p, (PseudoBoolean, QUBO, FiniteCSP)):
        from . import linear, quadratic, csp
        module = {PseudoBoolean: linear, QUBO: quadratic, FiniteCSP: csp}[type(p)]
        return module.models(p)
    if isinstance(p, TripleFormula):
        return triple_models(p)
    if isinstance(p, CircuitSAT):
        return circuit_models(p)
    if isinstance(p, (SubsetSum, Knapsack, Partition)):
        return numeric_models(p)
    if isinstance(p, Coloring):
        return coloring_models(p)
    if isinstance(p, (MaxSAT, WeightedMaxSAT)):
        return maxsat_models(p)
    if isinstance(p, MaxCut):
        return cut_models(p)
    if isinstance(p, SteinerTree):
        return steiner_models(p)
    if isinstance(p, DominatingSet):
        return dominating_models(p)
    if isinstance(p, STPath):
        return (
            w
            for w in paths(HamiltonianPath(p.graph))
            if w[0] == p.start and w[-1] == p.end
        )
    raise TypeError("unsupported ranked domain")


def solve(p):
    return next(models(p), None)


def brute(p):
    if isinstance(p,LongestWalk):
        from .walks import brute as walk_brute
        return walk_brute(p)
    if isinstance(p,CliquePartition):
        from .partitions import brute as partition_brute
        return partition_brute(p)
    if isinstance(p, GraphMapping):
        choices = (permutations(range(p.host.nvertices), p.pattern.nvertices) if p.injective
                   else product(range(p.host.nvertices), repeat=p.pattern.nvertices))
    elif isinstance(p, (ListColoring3, Precoloring3)):
        choices = product(range(3), repeat=p.graph.nvertices)
    elif isinstance(p, FiniteCSP):
        choices = product(*p.domains)
    elif isinstance(p, Coloring):
        choices = product(range(p.colors), repeat=p.graph.nvertices)
    elif isinstance(p, STPath):
        choices = permutations(range(p.graph.nvertices))
    else:
        choices = product((False, True), repeat=p.parameters["witness_bits"])
    return (tuple(w) for w in choices if p.accepts(tuple(w)))


def count(p):
    if isinstance(p,LongestWalk):
        from .walks import count as walk_count
        return walk_count(p)
    if isinstance(p,CliquePartition):
        from .partitions import count as partition_count
        return partition_count(p)
    if isinstance(p,GraphDeletion):
        from .deletions import count as deletion_count
        return deletion_count(p)
    if isinstance(p, (SetPacking, ExactThreeCover, ThreeMatching, PerfectThreeMatching)):
        from .set_matching import count as set_matching_count
        return set_matching_count(p)
    if isinstance(p, (ListColoring3, Precoloring3)):
        from .color_lists import count as color_list_count
        return color_list_count(p)
    if isinstance(p, GraphMapping):
        from .graph_maps import count as mapping_count
        return mapping_count(p)
    if isinstance(p, (PseudoBoolean, QUBO, FiniteCSP)):
        from . import linear, quadratic, csp
        module = {PseudoBoolean: linear, QUBO: quadratic, FiniteCSP: csp}[type(p)]
        return module.count(p)
    if isinstance(p, Coloring):
        from .coloring import count as coloring_count

        return coloring_count(p)
    if isinstance(p, MaxCut):
        from .cut_elimination import count_if_tight

        result = count_if_tight(p)
        if result is not None:
            return result
    if isinstance(p, SteinerTree):
        from .steiner import exact_cover_view, cover_network_count

        view = exact_cover_view(p)
        if view is not None:
            return cover_network_count(view)
    if isinstance(p, TripleFormula):
        return triple_count(p)
    if isinstance(p, CircuitSAT):
        return circuit_count(p)
    if isinstance(p, (SubsetSum, Knapsack, Partition)):
        from .numeric import count as numeric_count

        return numeric_count(p)
    return sum(1 for _ in models(p))
