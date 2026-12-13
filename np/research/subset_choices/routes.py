"""One choice per literal, with a separate optional count bit."""

from itertools import combinations
from math import comb

from np.classic import VertexSubset
from np.encodings.normalization import normalized_clauses
from np.graphs import Graph
from np.model import CNF
from np.reductions import Reduction
from np.research import bijective_context
from np.routing import build_path

CONTRACTS = ('decision', 'exact', 'strict_division')
TARGETS = ('independent-set', 'vertex-cover', 'clique', 'set-packing')
TAILS = {t: (f'V01-independent-set-{t}',) for t in TARGETS[1:3]}
TAILS.update({'independent-set': (), 'set-packing': ('SM02',)})


def consumers(data, catalogue):
    replace = {'S01': ('3sat', 'independent-set', 'threecnf_to_independent_set', {})}
    adapters = {TAILS[t][0]: ('independent-set', t, 'subset_duality', dict(target_id=t))
                for t in TARGETS[1:3]}
    adapters['SM02'] = ('independent-set', 'set-packing', 'independent_to_packing', {})
    return bijective_context.consumers(data, catalogue, replace, adapters)


def clauses(p):
    """Canonical S01 order, also for the direct arbitrary-width SAT entry."""
    return tuple(sorted(tuple(sorted(row, key=abs)) for row in normalized_clauses(p)))


def _frontier(n, widths):
    if not widths or 0 in widths:
        return (None,)
    i = widths.index(min(widths))
    d = widths[i]
    if d <= 2:
        return (i,)
    v = 2*n + sum(widths)
    if (d == 3 and v < 15) or (d == 4 and v < 13):
        return None, i
    return (None,)


def clique_frontier(p):
    """Nondominated strict tags in increasing vertex count. None means a free pair."""
    return _frontier(p.nvars, tuple(map(len, clauses(p))))


def _scheme(p, widths, target_id, contract, unit, edges_first):
    if target_id not in TARGETS or contract not in CONTRACTS:
        raise ValueError('unknown target or counting contract')
    if unit is not None and (contract != 'strict_division' or type(unit) is not int
                             or not 0 <= unit < len(widths) or widths[unit] != 1 or 0 in widths):
        raise ValueError('only a surviving unit clause may carry the division bit')
    if type(edges_first) is not bool or (edges_first and (target_id != 'clique'
            or contract != 'strict_division' or unit is not None)):
        raise ValueError('edges_first selects a strict Clique endpoint')
    if target_id == 'clique':
        if contract == 'decision':
            return 'exact', None
        if contract == 'strict_division' and unit is None:
            return contract, _frontier(p.nvars, widths)[-1 if edges_first else 0]
    return contract, unit


def _dimensions(p, widths, target_id, contract, clone):
    n = p.nvars + int(contract == 'strict_division' and clone is None)
    if 0 in widths:
        v, e, k = 0, 0, 1
    else:
        v = 2*n + sum(widths)
        e = n + sum(comb(d+1, 2) if contract == 'decision' else d*d for d in widths)
        k = n + len(widths)
        if clone is not None:
            d = widths[clone]
            v += d
            e += 2*d*d
    if target_id == 'set-packing':
        return v, e, 2*e, k
    if target_id == 'clique':
        e = comb(v, 2)-e
    return v, e, v-k if target_id == 'vertex-cover' else k


def dimensions(p, target_id, contract, unit=None, *, edges_first=False):
    """Output vertices, edges, threshold, or rows, elements, incidences, threshold."""
    widths = tuple(map(len, clauses(p)))
    mode, clone = _scheme(p, widths, target_id, contract, unit, edges_first)
    return _dimensions(p, widths, target_id, mode, clone)


def vector(q):
    if q.kind == 'set-packing':
        return len(q.sets), q.universe, sum(map(len, q.sets)), q.threshold
    return q.graph.nvertices, len(q.graph.edges), q.threshold


def _independent(p, source_id, rows, contract, clone):
    strict = contract == 'strict_division'
    free = strict and clone is None
    n = p.nvars + int(free)
    v, e, k = _dimensions(p, tuple(map(len, rows)), 'independent-set', contract, clone)
    edges, offsets = [], []
    if () not in rows:
        edges.extend((2*i, 2*i+1) for i in range(n))
        start = 2*n
        for i, row in enumerate(rows):
            offsets.append(start)
            copies = 2 if clone == i else 1
            stop = start + copies*len(row)
            edges.extend(combinations(range(start, stop), 2))
            for j, lit in enumerate(row):
                pins = (lit,) if contract == 'decision' else (lit, *(-a for a in row[:j]))
                for t in range(copies):
                    edges.extend((2*(abs(a)-1)+int(a < 0), start+copies*j+t) for a in pins)
            start = stop

    q = VertexSubset(Graph(v, tuple(edges), False), k, 'independent-set')
    if len(edges) != e or len(q.graph.edges) != e:
        raise AssertionError('conflict edge tally mismatch')

    def encode(w, tag):
        if not p.accepts(w) or type(tag) is not int or not 0 <= tag <= int(strict):
            raise ValueError('invalid assignment or tag')
        bits = [False]*v
        for i, bit in enumerate(w):
            bits[2*i+bit] = True
        if free:
            bits[2*p.nvars+tag] = True
        for i, (base, row) in enumerate(zip(offsets, rows, strict=True)):
            first = next(j for j, a in enumerate(row) if w[abs(a)-1] == (a > 0))
            bits[base+(2*first+tag if clone == i else first)] = True
        return tuple(bits)

    def decode(y):
        if not q.accepts(y):
            raise ValueError('invalid independent set')
        tag = 0
        if free:
            tag = int(y[2*p.nvars+1])
        elif clone is not None:
            start = offsets[clone]
            tag = int(any(y[start+1:start+2*len(rows[clone]):2]))
        return tuple(y[1:2*p.nvars:2]), tag

    counting = dict(decision='decision_only', exact='bijective', strict_division='constant_factor')
    unit = clone if clone is not None and len(rows[clone]) == 1 else None
    return Reduction(f'clause-choices-{contract}', source_id, q.kind, p, q, counting[contract], q.size,
                     lambda y: decode(y)[0], lambda w: encode(w, 0),
                     dict(count_factor=2, unit=unit, clone=clone) if strict else None,
                     encode if strict else None, decode if strict else None)


def through_prefix(prefix, target_id, *, contract='exact', unit=None, edges_first=False):
    p = prefix.target
    if not isinstance(p, CNF) or prefix.target_id not in ('3sat', 'sat'):
        raise ValueError('expected a SAT or 3SAT prefix')
    rows = clauses(p)
    mode, clone = _scheme(p, tuple(map(len, rows)), target_id, contract, unit, edges_first)
    middle = _independent(p, prefix.target_id, rows, mode, clone)
    tail = build_path('independent-set', TAILS[target_id], middle.target)
    if vector(tail.target) != dimensions(p, target_id, contract, unit, edges_first=edges_first):
        raise AssertionError('adapter size mismatch')
    return bijective_context.surround(prefix, middle, tail)


def build(p, target_id='independent-set', *, contract='exact', unit=None, edges_first=False,
          source_id='3sat'):
    return through_prefix(build_path(source_id, (), p), target_id, contract=contract,
                          unit=unit, edges_first=edges_first)
