"""Small, independently checked graph certificates; no optimization oracle."""
from itertools import combinations
from .graphs import Graph


def check_independence_certificate(graph, witness, labels, *, size=None):
    """A size-r independent set plus r clique classes certifies alpha=r."""
    if not isinstance(graph, Graph) or graph.directed:
        return False
    if not isinstance(witness, (tuple, list)) or not isinstance(labels, (tuple, list)):
        return False
    n = graph.nvertices
    if len(witness) != n or len(labels) != n or any(type(x) is not bool for x in witness):
        return False
    r = sum(witness) if size is None else size
    if type(r) is not int or r < 0 or sum(witness) != r:
        return False
    if any(type(x) is not int or not 0 <= x < r for x in labels):
        return False
    if any(witness[u] and witness[v] for u, v in graph.edges):
        return False
    groups = {}
    for v, label in enumerate(labels):
        groups.setdefault(label, []).append(v)
    edges = set(graph.edges)
    return all((u, v) in edges for group in groups.values() for u, v in combinations(group, 2))


def certified_polarity_mask(problem, witness, labels):
    """Construct a polarity from a checked matching graph certificate.

    This accepts a certificate for the conflict graph. It does not assert that
    every graph has such a certificate or find one for an arbitrary graph.
    With a conflict and a retained cardinality row it attains every size
    coordinate. Without conflicts it gives a one-bit RHS; the registered
    cardinality-only portfolio is needed for the complete field frontier.
    """
    from .classic import VertexSubset, conflict_pairs
    if not isinstance(problem, VertexSubset):
        raise ValueError('graph subset instance required')
    n, k = problem.graph.nvertices, problem.threshold
    if not 0 <= k <= n:
        raise ValueError('natural threshold within the vertex order required')
    graph = Graph(n, conflict_pairs(problem), False)
    if not check_independence_certificate(graph, witness, labels):
        raise ValueError('valid independent-set/clique-partition certificate required')
    independent = [v for v, selected in enumerate(witness) if selected]
    cover = problem.kind == 'vertex-cover'
    required = k if cover else n-k
    if len(independent) < required:
        return tuple(v < k for v in range(n))
    chosen = set(independent[:required])
    return tuple((v in chosen) if cover else (v not in chosen) for v in range(n))
