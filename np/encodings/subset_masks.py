"""Polynomial polarity proposals and local checks; no solving or ILP emission."""
from heapq import heapify, heappop, heappush


def independent_hint(n, edges, reverse=False):
    """Minimum current degree, with one fixed vertex-label tie order."""
    adjacent = [set() for _ in range(n)]
    for u, v in edges:
        adjacent[u].add(v)
        adjacent[v].add(u)
    alive = set(range(n))
    degree = [len(row) for row in adjacent]
    queue = [(degree[v], -v if reverse else v, v) for v in alive]
    heapify(queue)
    answer = []
    while alive:
        while True:
            d, _, v = heappop(queue)
            if v in alive and d == degree[v]:
                break
        answer.append(v)
        removed = {v} | (adjacent[v] & alive)
        alive.difference_update(removed)
        for gone in removed:
            for u in adjacent[gone] & alive:
                degree[u] -= 1
                heappush(queue, (degree[u], -u if reverse else u, u))
    return tuple(answer)


def acceptable(n, edges, k, cover, proposal):
    """Check only the sufficient one-bit certificate, including strict types."""
    if type(k) is not int or type(cover) is not bool or not isinstance(proposal, tuple):
        return False
    if len(proposal) != n or any(type(x) is not bool for x in proposal) or sum(proposal) != k:
        return False
    return all(not (proposal[u] and proposal[v]) if cover else proposal[u] or proposal[v]
               for u, v in edges)


def choose_mask(p, plan, strategy='checked-greedy'):
    """Return an improving arbitrary mask, or None for the lazy prefix.

    Every successful proposal has exactly the old prefix cardinality. Both
    coefficient fields are two bits in this branch; a checked proposal reduces
    the RHS field from two bits to one. Failed proposals do not change output.
    """
    if type(strategy) is not str or strategy not in ('checked-greedy', 'prefix'):
        raise ValueError('checked-greedy or prefix mask strategy required')
    n = p.graph.nvertices
    k = p.threshold
    cover = p.kind == 'vertex-cover'
    if (strategy == 'prefix' or plan.resolution != 'rows' or not plan.keep_cardinality
            or not 0 < k < n or plan.flipped_prefix != k):
        return None
    q = n*(n-1)//2-len(p.graph.edges) if p.kind == 'clique' else len(p.graph.edges)
    if not q:
        return None
    from ..classic import conflict_pairs
    edges = conflict_pairs(p)
    if not edges:
        return None
    prefix_one = all(not (u < k and v < k) if cover else u < k or v < k for u, v in edges)
    if prefix_one:
        return None
    first, last = independent_hint(n, edges), independent_hint(n, edges, True)
    hint = last if len(last) > len(first) else first
    selected = set(hint[:k if cover else n-k])
    proposal = tuple((i in selected) if cover else (i not in selected) for i in range(n))
    return proposal if acceptable(n, edges, k, cover, proposal) else None


def shape(p, prefix, mask=None):
    """Selected cardinality and inside/outside conflicts, without ILP emission."""
    n = p.graph.nvertices
    q = n*(n-1)//2-len(p.graph.edges) if p.kind == 'clique' else len(p.graph.edges)
    t = prefix if mask is None else sum(mask)
    if t == 0:
        return t, 0, q
    if t == n:
        return t, q, 0
    if mask is None:
        inside = sum(u < prefix and v < prefix for u, v in p.graph.edges)
        outside = sum(u >= prefix and v >= prefix for u, v in p.graph.edges)
    else:
        inside = sum(mask[u] and mask[v] for u, v in p.graph.edges)
        outside = sum(not mask[u] and not mask[v] for u, v in p.graph.edges)
    if p.kind == 'clique':
        inside = t*(t-1)//2-inside
        outside = (n-t)*(n-t-1)//2-outside
    return t, inside, outside
