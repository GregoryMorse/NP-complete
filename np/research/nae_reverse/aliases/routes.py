"""Signed to positive NAE with one physical wire per required polarity."""

from dataclasses import replace
from itertools import combinations

from np.families.boolean import TripleFormula
from np.reductions import Reduction
from np.research import bijective_context
from np.research.nae_reverse.fibers import routes as signed
from np.routing import certified_primitive
from np.transforms.boolean import nae_positive_shape

CONTRACTS = signed.CONTRACTS
RAW = 'positive-nae-3sat'
PINNED = 'normalized-positive-nae-3sat'
STEP = 'B06-nae-3sat'


def consumers(data, catalogue):
    entry = next((r for r in data['implementations'] if r['id'] == STEP), None)
    if (entry and certified_primitive(entry) and
            (entry['source'], entry['target'], entry['function'], entry.get('options')) ==
            (signed.RAW, RAW, 'nae_positive', {}) and
            {signed.RAW, RAW} <= set(data['frontier']['implemented_problem_ids'])):
        yield dict(id=STEP, source=signed.RAW, target=RAW, prefix=[], suffix=[STEP])


def raw_consumers(data, catalogue):
    if not list(consumers(data, catalogue)):
        return
    before = {(r['source'], tuple(r['prefix'] + r['suffix']))
              for r in signed.raw_consumers(data, catalogue)}
    for r in catalogue['routes']:
        path = r['steps']
        if (r['target'] == RAW and path[-1:] == [STEP] and r['status'] == 'tested'
                and r['counting'] == 'constant_factor' and r.get('count_factor') == 2
                and (r['source'], tuple(path[:-1])) in before):
            yield dict(id=r['id'], source=r['source'], target=RAW, prefix=path[:-1], suffix=[STEP])


def dimensions(p, tagged=False):
    """Output labels and rows before any witness is constructed."""
    rows, bad, neg, binary = nae_positive_shape(p)
    if bad:
        return 5 + tagged, 10
    mixed = set(neg).intersection(x for row in rows for x in row)
    if not mixed and not binary:
        return p.nvars + tagged, len(rows)
    r = len(mixed - {1})
    free = sum(len(set(row)) == 2 and all(abs(x) != 1 for x in row) for row in rows)
    return p.nvars + r + 4 + tagged, 9 + 2*r + len(rows) + free


def build(p, *, contract='exact'):
    """Direct B06 alternative. A separate raw tag is for strict-division audits only."""
    if (not isinstance(p, TripleFormula) or p.kind not in (signed.RAW, signed.PINNED)
            or contract not in CONTRACTS or (p.normalized and contract == 'strict_division')):
        raise ValueError('expected signed NAE and a compatible counting contract')
    tagged = contract == 'strict_division'
    clean, bad, negatives, binary = nae_positive_shape(p)
    invert = set(negatives).difference(x for row in clean for x in row)
    mixed = [i for i in negatives if i not in invert]
    data = [i for i in mixed if i != 1]
    enabled = not bad and bool(mixed or binary)

    def rotate(w):
        # Complement the entire word if needed to keep the first coordinate.
        return tuple(v ^ (i in invert) ^ (1 in invert) for i, v in enumerate(w, 1))

    def encode(w):
        y = rotate(w)
        if enabled:
            y += tuple(not y[i-1] for i in data) + (y[0], not y[0], not y[0], not y[0])
        return y + (False,) if tagged else y

    def decode(y):
        return rotate(y[:p.nvars])

    if bad:
        n, rows = 5, list(combinations(range(1, 6), 3))
    elif not enabled:
        n, rows = p.nvars, [tuple(map(abs, row)) for row in clean]
    else:
        f = p.nvars + len(data) + 1
        n = f + 3
        opposite = {i: p.nvars + j for j, i in enumerate(data, 1)}
        opposite[1] = f + 1
        rows = list(combinations((1, f, f+1, f+2, f+3), 3))[:-1]
        for i in data:
            rows.extend(((i, opposite[i], f), (i, opposite[i], f+1)))
        for row in clean:
            ports = tuple(-x if abs(x) in invert else x for x in dict.fromkeys(row))
            wires = tuple(x if x > 0 else opposite[-x] for x in ports)
            if len(wires) == 3:
                rows.append(wires)
            else:
                refs = (f,) if 1 in ports else (f+2,) if -1 in ports else (f, f+2)
                rows.extend(wires + (ref,) for ref in refs)
    q = TripleFormula(n + tagged, tuple(rows), PINNED if p.normalized else RAW)
    if (q.nvars, len(q.clauses)) != dimensions(p, tagged):
        raise AssertionError('positive NAE size mismatch')
    r = Reduction('positive-nae-aliases', p.kind, q.kind, p, q, 'bijective', q.size, decode, encode)
    if tagged:
        return replace(r, counting='constant_factor', metadata={'count_factor': 2},
                       encode_tagged=lambda w, t: encode(w)[:-1] + (bool(t),),
                       decode_tagged=lambda y: (decode(y), int(y[-1])))
    return replace(r, counting='decision_only') if contract == 'decision' else r


def through_prefix(prefix, *, contract='exact'):
    """A fixed exact prefix to CNF, signed NAE in the requested mode, then a bijection."""
    middle = signed.build(prefix.target, source_id=prefix.target_id, contract=contract)
    return bijective_context.surround(prefix, middle, build(middle.target))
