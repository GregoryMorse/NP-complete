"""Finite independent oracles for projected cell widths and fiber transport."""
from itertools import product

from np.circuits import CircuitCNF


KINDS = ('half', 'full', 'and', 'or', 'xor')
LAYOUTS = tuple((kind, 'native') for kind in KINDS) + (('half', 'catalogue'), ('full', 'catalogue'))
BOUNDARY = dict(half=4, full=5, **{'and': 3, 'or': 3, 'xor': 3})


def bits(n, code):
    return tuple(bool(code >> i & 1) for i in range(n))


def code(word):
    return sum(int(b) << i for i, b in enumerate(word))


def holds(rows, word):
    return all(any(word[abs(l)-1] == (l > 0) for l in row) for row in rows)


def relation(kind, word):
    if kind == 'half':
        a, b, s, c = map(int, word)
        return a+b == s+2*c
    if kind == 'full':
        a, b, c, s, t = map(int, word)
        return a+b+c == s+2*t
    a, b, out = word
    return out == (a and b if kind == 'and' else a or b if kind == 'or' else a != b)


def cell(kind, layout, division):
    circuit = CircuitCNF(3 if kind == 'full' else 2, constant=False)
    if kind == 'half':
        circuit.half_adder(1, 2)
    elif kind == 'full':
        circuit.full_adder(1, 2, 3)
    elif kind == 'and':
        circuit.and_gate(1, 2)
    elif kind == 'or':
        circuit.or_gate((1, 2))
    else:
        circuit.xor_gate(1, 2)
    target = circuit.finish()
    rows = target.clauses
    ports = (0, 1, 2, 4, 5) if kind == 'full' else tuple(range(BOUNDARY[kind]))
    permutation = (0, 1, 2, 5, 3, 4) if kind == 'full' and layout == 'catalogue' else tuple(range(target.nvars))
    renamed = tuple(tuple((1 if l > 0 else -1)*(permutation[abs(l)-1]+1) for l in row) for row in rows)
    return dict(rows=renamed, n=target.nvars+int(division), ports=tuple(permutation[i] for i in ports),
                permutation=permutation, factor=2 if division else 1)


def cell_image(kind, layout, word, tag=None):
    raw = tuple(word) if kind != 'full' else (*word[:3], word[1] != word[2], *word[3:])
    permutation = (0, 1, 2, 5, 3, 4) if kind == 'full' and layout == 'catalogue' else tuple(range(len(raw)))
    result = [False]*len(raw)
    for i, b in enumerate(raw):
        result[permutation[i]] = b
    return tuple(result) + (() if tag is None else (tag,))


def normalized_clause(n, identifier):
    row = []
    for i in range(n):
        digit = identifier // (3**i) % 3
        if digit:
            row.append((i+1) * (1 if digit == 1 else -1))
    return tuple(row)


def normalized_formula(n, mask):
    return tuple(normalized_clause(n, j) for j in range(3**n) if mask >> j & 1)


def transport_cases():
    for n in range(3):
        modes = ('none', 'identity') + (('first',) if n else ())
        for mask in range(2**(3**n)):
            for mode in modes:
                ports = () if mode == 'none' else tuple(range(n)) if mode == 'identity' else (0, 0)
                for reverse in ((False, True) if n == 2 else (False,)):
                    for division in (False, True):
                        yield dict(n=n, mask=mask, mode=mode, ports=ports, reverse=reverse, division=division)


def transport_shape(c):
    n = c['n']
    permutation = tuple(reversed(range(n))) if c['reverse'] else tuple(range(n))
    original = normalized_formula(n, c['mask'])
    rows = tuple(tuple((1 if l > 0 else -1)*(permutation[abs(l)-1]+1) for l in row) for row in original)
    return original, rows, tuple(permutation[i] for i in c['ports']), permutation


def codec_cases():
    for b in range(7):
        for h in range(4):
            for u in range(2**(b+h)):
                yield ('prefix', b, h, u)
    for b in (0, 1, 3, 64, 128, 129):
        for h in (0, 1, 7):
            for u in sorted({0, 1, 2**b-1, 2**b, 2**(b+h)+2**b-1}):
                yield ('wide', b, h, u)
    for kind, b, stop in (('half', 4, 6), ('full', 5, 5)):
        for h in range(stop):
            for u in range(2**(b+h)):
                yield (kind, b, h, u)


def cell_keys():
    return {(kind, layout, division) for kind, layout in LAYOUTS for division in (False, True)}


def transport_key(c):
    return c['n'], c['mask'], c['mode'], c['reverse'], c['division']


def worlds(n):
    return product((False, True), repeat=n)
