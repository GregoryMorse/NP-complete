"""Tagged count recovery for a complete odd-order component and isolated vertices."""

from np.classic import ILPSize, signed_bits
from np.families.cuts import MaxCut
from np.reductions import Reduction

from .decision import decision_ilp


def odd_clique_division(source: MaxCut) -> Reduction:
    """Use the two-row layout at one below the odd clique's maximum cut.

    At order 2r+1 a side of size r+u in the clique cuts r(r+1)-u(u-1)
    edges. Every qualifying cut is balanced, since the next smaller
    score is two below the maximum. A feasible flag word omits at most
    one crossing edge. Zero denotes no omission, and the other tags
    name a crossing edge in graph order.
    """
    graph = source.graph
    edges = graph.edges
    order = len({v for edge in edges for v in edge})
    half = order // 2
    largest = half * (half + 1)
    if order < 3 or order % 2 == 0 or len(edges) != order * (order - 1) // 2:
        raise ValueError("the nonisolated vertices must form an odd clique")
    if source.threshold != largest - 1:
        raise ValueError("threshold must be one below the largest cut")

    n = graph.nvertices
    target = decision_ilp(source)
    width = n + len(edges)
    rows = 2 * len(edges) + 2
    rhs_bits = max(3, signed_bits((-source.threshold,)))
    predicted = ILPSize(width, rows, 7 * len(edges) + 1, 2, rhs_bits)
    if target.size != predicted:
        raise AssertionError("incorrect signed ILP size")

    def flags(side):
        return tuple(side[a] != side[b] for a, b in edges)

    def encode_tagged(side, tag):
        edge_flags = flags(side)
        if tag:
            crossing = [i for i, value in enumerate(edge_flags) if value]
            i = crossing[tag - 1]
            edge_flags = edge_flags[:i] + (False,) + edge_flags[i + 1:]
        return side + edge_flags

    def decode_tagged(word):
        side = word[:n]
        rank = 0
        for actual, crossing in zip(word[n:], flags(side), strict=True):
            if crossing:
                rank += 1
                if not actual:
                    return side, rank
        return side, 0

    def decode(word):
        if not target.accepts(word):
            raise ValueError("invalid ILP witness")
        return word[:n]

    return Reduction(id="odd_clique_cut_to_ilp", source_id="max-cut", target_id="binary-ilp",
                     source=source, target=target, counting="constant_factor",
                     predicted_size=predicted, encode=None, decode=decode,
                     metadata={"count_factor": largest + 1},
                     encode_tagged=encode_tagged, decode_tagged=decode_tagged)
