"""Uniform incidence weights indexed by universe size and largest row."""

from np.classic import ExactCover
from np.families.common import DomainSize, width
from np.families.steiner import SteinerTree
from np.graphs import Graph
from np.reductions import Reduction
from np.research import bijective_context
from np.routing import build_path

CONTRACTS = ('decision', 'exact', 'strict_division')


def consumers(data, catalogue):
    specs = {'K25-exact-steiner': ('exact-cover', 'steiner-tree', 'exact_to_steiner', {})}
    yield from bijective_context.consumers(data, catalogue, specs, {})


def parameters(p, contract):
    if not isinstance(p, ExactCover) or contract not in CONTRACTS:
        raise ValueError('expected indexed Exact Cover and a known counting contract')
    if len({e for row in p.sets for e in row}) != p.universe:
        return None
    d = max(map(len, p.sets), default=0)
    c = 0 if contract == 'decision' and (d <= 1 or d == p.universe) else d
    return d, c, p.universe*(c+1)


def dimensions(u, t, incidences, d, budget):
    m = t+incidences
    bw, bb = width((d,)), width((budget,))
    fields = dict(n_v=1+t+u, m_e=m, r=1+u, B=budget, b_w=bw, b_B=bb,
                  integer_payload_bits=m*bw+bb, witness_bits=m, witness='edge_subset_tree',
                  zero_edges='one_if_at_most_one_terminal')
    return DomainSize(tuple(sorted(fields.items())))


def build(p, *, contract='exact'):
    profile = parameters(p, contract)
    decision, strict = contract == 'decision', contract == 'strict_division'
    if profile is None:
        # Keep the sparse path independent of the binary-encoded universe.
        u, rows, d, c, budget = 1, (), 0, 0, 0
    else:
        d, c, budget = profile
        u = p.universe
        rows = ((),) + p.sets if strict else p.sets
    t = len(rows)
    hooks = tuple((0, i+1) for i in range(t))
    links = tuple((i+1, 1+t+e) for i, row in enumerate(rows) for e in row)
    graph = Graph(1+t+u, hooks+links, False)
    weights = tuple(map(len, rows)) + (c,)*len(links)
    q = SteinerTree(graph, weights, (0, *range(1+t, 1+t+u)), budget,
                    width(weights), width((budget,)))
    size = dimensions(u, t, sum(map(len, rows)), d, budget)
    if size != q.size:
        raise AssertionError('Steiner dimension mismatch')

    def encode(w, tag):
        if not p.accepts(w) or type(tag) is not int or not 0 <= tag <= int(strict):
            raise ValueError('invalid cover or tag')
        bits = (bool(tag), *w) if strict else tuple(w)
        return bits + tuple(bits[a-1] for a, _ in links)

    def decode(y):
        if not q.accepts(y):
            raise ValueError('invalid tree')
        if decision and d == u:
            first = next((i for i, row in enumerate(rows) if len(row) == u), None)
            return tuple(i == first for i in range(t)), 0
        if decision and d <= 1:
            seen = set()
            chosen = []
            for row in rows:
                chosen.append(bool(row) and row[0] not in seen)
                seen.update(row)
            return tuple(chosen), 0
        return tuple(y[int(strict):t]), int(y[0]) if strict else 0

    return Reduction('rank-steiner-penalty', 'exact-cover', 'steiner-tree', p, q,
                     'decision_only' if decision else 'constant_factor' if strict else 'bijective',
                     size, lambda y: decode(y)[0], lambda w: encode(w, 0),
                     {} if decision else dict(count_factor=1+int(strict)),
                     encode if strict else None, decode if strict else None)


def through_prefix(prefix, *, contract='exact'):
    if prefix.target_id != 'exact-cover':
        raise ValueError('expected a prefix ending in indexed Exact Cover')
    r = build(prefix.target, contract=contract)
    return bijective_context.surround(prefix, r, build_path(r.target_id, (), r.target))


def cover_view(q):
    """Recognize the numbered exact network from the weighted graph alone.

    Return the incidence rows and edge owners for cover_network_models.
    Decline cheap decision weights whenever a non-star tree could be valid.
    """
    u = len(q.terminals)-1
    t = q.graph.nvertices-u-1
    edges = q.graph.edges
    if u < 0 or t > len(edges) or q.terminals != (0, *range(1+t, 1+t+u)):
        return None
    if any(edges[i] != (0, i+1) for i in range(t)):
        return None
    rows = [[] for _ in range(t)]
    owners = list(range(t))
    for a, b in edges[t:]:
        if not 1 <= a <= t < b:
            return None
        rows[a-1].append(b-1-t)
        owners.append(a-1)
    sizes = tuple(map(len, rows))
    d = max(sizes, default=0)
    if q.weights[:t] != sizes or any(w != d for w in q.weights[t:]):
        return None
    if q.budget != (u*(d+1) if d else 0):
        return None
    return u, tuple(map(tuple, rows)), tuple(owners)
