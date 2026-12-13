"""One choice per literal, with a separate optional count bit."""

from itertools import combinations
from math import comb

from np.classic import VertexSubset, normalized_clauses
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


def dimensions(p, target_id, contract, unit=None):
    """Output vertices, edges, threshold, or rows, elements, incidences, threshold."""
    if target_id not in TARGETS or contract not in CONTRACTS:
        raise ValueError('unknown target or counting contract')
    widths = tuple(map(len, normalized_clauses(p)))
    if unit is not None and (contract != 'strict_division' or type(unit) is not int
                             or not 0 <= unit < len(widths) or widths[unit] != 1 or 0 in widths):
        raise ValueError('only a surviving unit clause may carry the division bit')
    n = p.nvars + int(contract == 'strict_division' and unit is None)
    if 0 in widths:
        v, e, k = 0, 0, 1
    else:
        v = 2*n + sum(widths)
        e = n + sum(comb(d+1, 2) if contract == 'decision' else d*d for d in widths)
        k = n + len(widths)
        if unit is not None:
            v += 1
            e += 2
    if target_id == 'set-packing':
        return v, e, 2*e, k
    if target_id == 'clique':
        e = comb(v, 2)-e
    return v, e, v-k if target_id == 'vertex-cover' else k


def vector(q):
    if q.kind == 'set-packing':
        return len(q.sets), q.universe, sum(map(len, q.sets)), q.threshold
    return q.graph.nvertices, len(q.graph.edges), q.threshold


def _independent(p, contract, unit):
    if not isinstance(p, CNF) or contract not in CONTRACTS:
        raise ValueError('expected a CNF and a valid contract')
    rows = normalized_clauses(p)
    strict = contract == 'strict_division'
    free = strict and unit is None
    n = p.nvars + int(free)
    v, e, k = dimensions(p, 'independent-set', contract, unit)
    edges, offsets = [], []
    if () not in rows:
        edges.extend((2*i, 2*i+1) for i in range(n))
        start = 2*n
        for i, row in enumerate(rows):
            offsets.append(start)
            block = row*2 if unit == i else row
            edges.extend(combinations(range(start, start+len(block)), 2))
            for j, lit in enumerate(block):
                pins = (lit,) if contract == 'decision' or unit == i else (lit, *(-a for a in row[:j]))
                edges.extend((2*(abs(a)-1)+int(a < 0), start+j) for a in pins)
            start += len(block)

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
            bits[base+(tag if unit == i else first)] = True
        return tuple(bits)

    def decode(y):
        if not q.accepts(y):
            raise ValueError('invalid independent set')
        tag_base = 2*p.nvars if unit is None else offsets[unit]
        return tuple(y[1:2*p.nvars:2]), int(y[tag_base+1]) if strict else 0

    counting = dict(decision='decision_only', exact='bijective', strict_division='constant_factor')
    return Reduction(f'clause-choices-{contract}', '3sat', q.kind, p, q, counting[contract], q.size,
                     lambda y: decode(y)[0], lambda w: encode(w, 0),
                     dict(count_factor=2, unit=unit) if strict else None,
                     encode if strict else None, decode if strict else None)


def through_prefix(prefix, target_id, *, contract='exact', unit=None):
    if target_id not in TAILS:
        raise ValueError('unknown target')
    middle = _independent(prefix.target, contract, unit)
    tail = build_path('independent-set', TAILS[target_id], middle.target)
    if vector(tail.target) != dimensions(prefix.target, target_id, contract, unit):
        raise AssertionError('adapter size mismatch')
    return bijective_context.surround(prefix, middle, tail)


def build(p, target_id='independent-set', *, contract='exact', unit=None):
    return through_prefix(build_path('3sat', (), p), target_id, contract=contract, unit=unit)
