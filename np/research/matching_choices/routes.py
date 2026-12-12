"""One private three-coordinate matching table per signed exact-one clause."""

from np.families.boolean import TripleFormula
from np.families.set_matching import PerfectThreeMatching
from np.reductions import Reduction
from np.research import bijective_context
from np.routing import build_path

FALSE_SLOTS = ((1,), (1, 2), (2,))
PERFECT = 'perfect-3-dimensional-matching'
MATCHING = '3-dimensional-matching'
CONTRACTS = ('decision', 'exact', 'strict_division')
STARTS = {'SM10-' + src: (src, PERFECT, 'exact_one_to_perfect_matching', dict(source_id=src))
          for src in ('1-in-3sat', 'positive-1-in-3sat')}
ADAPTERS = {
    'SM05': (PERFECT, 'x3c', 'perfect_matching_to_x3c', {}),
    'SM06': (PERFECT, MATCHING, 'perfect_to_matching', {}),
    'SM07-' + PERFECT: (PERFECT, 'set-packing', 'matching_to_packing', dict(source_id=PERFECT)),
}
ENDINGS = {PERFECT: (), **{sig[1]: (key,) for key, sig in ADAPTERS.items()}}


def consumers(data, catalogue):
    return bijective_context.consumers(data, catalogue, STARTS, ADAPTERS)


def through_prefix(prefix, endpoint=PERFECT, *, contract='exact'):
    if endpoint not in ENDINGS:
        raise ValueError('unsupported matching endpoint')
    middle = build(prefix.target, contract=contract)
    after = build_path(PERFECT, ENDINGS[endpoint], middle.target)
    return bijective_context.surround(prefix, middle, after)


def build(p, *, contract='exact'):
    if not isinstance(p, TripleFormula) or not p.exact_one:
        raise ValueError('expected signed or positive exact-one clauses')
    if contract not in CONTRACTS:
        raise ValueError('unknown counting contract')
    decision = contract == 'decision'
    strict = contract == 'strict_division'
    groups = [[] for _ in range(p.nvars)]
    literals = [x for c in p.clauses for x in c]
    for i, x in enumerate(literals):
        groups[abs(x)-1].append(i)
    free = [j for j, g in enumerate(groups) if not g]
    successors = {i: g[(t+1) % len(g)] for g in groups for t, i in enumerate(g)}
    triples = []
    blocks = []
    for i, x in enumerate(literals):
        j, pos = divmod(i, 3)
        slots = (1, 2) if strict and not j else FALSE_SLOTS[pos]
        indices = {}
        for slot in (0, *slots):
            value = (slot == 0) == (x > 0)
            indices[slot] = len(triples)
            triples.append((3*j+slot, i, i if value else successors[i]))
        blocks.append(indices)
    tail = len(triples)
    m = len(p.clauses)
    spare = int(strict and not m)
    pairs = 0 if decision else len(free)+spare
    for j in range(pairs):
        i = 3*m+2*j
        triples.extend(((i, i, i), (i+1, i+1, i+1), (i, i+1, i+1), (i+1, i, i)))
    q = PerfectThreeMatching(3*m+2*pairs, tuple(triples))
    if len(q.triples) != 7*m+4*pairs+2*int(strict and m > 0):
        raise AssertionError('matching size map failed')

    def forward(w, tag):
        if not p.accepts(w) or type(tag) is not int or not 0 <= tag <= int(strict):
            raise ValueError('expected a solution and valid tag')
        y = [False]*tail
        for j, clause in enumerate(p.clauses):
            available = iter((2, 1) if tag and j == 0 else (1, 2))
            for t, x in enumerate(clause):
                slot = 0 if w[abs(x)-1] == (x > 0) else next(available)
                y[blocks[3*j+t][slot]] = True
        if not decision:
            bits = [w[i] for i in free]
            if spare:
                bits.append(bool(tag))
            for bit in bits:
                y.extend((not bit, not bit, bit, bit))
        return tuple(y)

    def back(y):
        if not q.accepts(y):
            raise ValueError('invalid perfect matching')
        w = [False]*p.nvars
        for i, group in enumerate(groups):
            if group:
                j = group[0]
                w[i] = y[blocks[j][0]] == (literals[j] > 0)
        if not decision:
            for j, i in enumerate(free):
                w[i] = y[tail+4*j+2]
        tag = 0
        if strict and m:
            first = next(b for b in blocks[:3] if not y[b[0]])
            tag = int(y[first[2]])
        elif spare:
            tag = int(y[-1])
        return tuple(w), tag

    return Reduction(f'compact-{p.kind}-matching-{contract}', p.kind, q.kind, p, q,
                     'decision_only' if decision else 'constant_factor' if strict else 'bijective',
                     q.size, lambda y: back(y)[0], lambda w: forward(w, 0),
                     {} if decision else dict(count_factor=1+int(strict)),
                     forward if strict else None, back if strict else None)
