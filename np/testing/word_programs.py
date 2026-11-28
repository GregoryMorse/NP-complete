"""Finite word/weighted-row cases and independent integer and size oracles."""
from itertools import product

from np.circuits import CircuitCNF
from np.encodings.weighted_words import emit
from np.testing.seeded_rows import cases as seed_cases


def cases():
    result, seen, units = [], set(), set()

    def add(kind, n, constant, left, right, terms, width, bound, extra, label):
        key = kind, n, constant, tuple(left), tuple(right), tuple(map(tuple, terms)), width, bound, tuple(map(tuple, extra))
        if key in seen:
            return
        seen.add(key)
        result.append(dict(id=f'{kind}/{len(result):04d}', kind=kind, n=n, constant=constant,
            left=list(left), right=list(right), terms=[list(t) for t in terms], width=width,
            bound=bound, extra=[list(row) for row in extra], label=label))

    def word(n, constant, left, right, label):
        for extra in ([], [[]]):
            add('word', n, constant, left, right, (), len(left), 0, extra, label)
        group = n, constant, len(left)
        if n and group not in units:
            units.add(group)
            add('word', n, constant, left, right, (), len(left), 0,
                [[n], [1, -1], [n, n]], 'source-unit-repeat-tautology')

    for n in (0, 1):
        for constant in (False, True):
            limit = n+constant
            literals = tuple(range(1, limit+1))+tuple(range(-limit, 0))
            for width in range(3):
                for refs in product(literals, repeat=2*width):
                    word(n, constant, refs[:width], refs[width:], 'complete-small-signed-words')
    for n, constant in ((1, False), (0, True)):
        for refs in product((1, -1), repeat=6):
            word(n, constant, refs[:3], refs[3:], 'complete-three-bit-aliases')
    for n in (2, 3):
        for constant in (False, True):
            for width in range(5):
                for a, b in ((1, n), (-n, 1), (1, -1)):
                    left = tuple((a, b)[i % 2] for i in range(width))
                    word(n, constant, left, tuple(-lit for lit in reversed(left)), 'unused-signed-boundaries')
    cube = [[i+1 if flag else -i-1 for i, flag in enumerate(bits)] for bits in product((False, True), repeat=3)]
    for extra in (cube, *(cube[:i]+cube[i+1:] for i in range(8)), [[1], [-1]], [[1, 1, -1]]):
        add('word', 3, False, (1, 2, 3), (3, -2, 1), (), 3, 0, extra, 'complete-cube-boundaries')
    for width in (7, 65, 128, 129):
        for n, constant in ((0, True), (2, False), (2, True)):
            left = tuple(1 if i % 2 else -1 for i in range(width))
            word(n, constant, left, tuple(-v for v in left), 'wide-word-wrap-and-id-crossings')
    for case in seed_cases():
        add('row', case['n'], True, (), (), case['terms'], case['width'], case['bound'], (), case['label'])
    for extra in (cube, *(cube[:i]+cube[i+1:] for i in range(8)), [[1], [-1]], [[1, 1, -1]]):
        add('row', 3, True, (), (), ((1, 1), (-2, 2), (3, 1)), 3, 2, extra, 'constrained-row-cube-boundaries')
    return result


def native(case, *, reference=False):
    c = CircuitCNF(case['n'], constant=case['constant'])
    if case['kind'] == 'word':
        ports = c.add_words(case['left'], case['right']) if reference else c.add_words_modular(case['left'], case['right'])
    else:
        ports = emit(c, case['terms'], case['width'], addition='full' if reference else 'modular')
        c.at_most_constant(ports, case['bound'])
    for row in case['extra']:
        c.clause(row)
    return c, tuple(ports)


def word_cost(width):
    if width == 0:
        return 0, 0, 0
    if width == 1:
        return 1, 4, 12
    return 3*width-2, 10*width-6, 30*width-20


def parameters(case, division=False):
    width = case['width']
    h, m, l = word_cost(width)
    if case['kind'] == 'row':
        additions = max(len(case['terms'])-1, 0)
        gates, zeros = max(width-1, 0), width-case['bound'].bit_count()
        h, m, l = h*additions+gates, m*additions+3*gates+zeros, l*additions+7*gates+2*zeros
        k = 3 if width*additions+gates else 2 if zeros else 0
    else:
        k = 3 if width else 0
    delta = int(case['constant'])
    return dict(N=case['n']+delta+h+division, M=delta+m+len(case['extra']),
        L=delta+l+sum(map(len, case['extra'])),
        K=max(delta, k, max(map(len, case['extra']), default=0)), factor=1+division)


def literal(bits, ref):
    return bits[abs(ref)-1] == (ref > 0)


def result_value(image, ports):
    return sum(int(literal(image, ref)) << i for i, ref in enumerate(ports))


def oracle(case, bits):
    inputs = tuple(bits)+((False,) if case['constant'] else ())
    if case['kind'] == 'word':
        total = result_value(inputs, case['left'])+result_value(inputs, case['right'])
    else:
        total = sum(coefficient for ref, coefficient in case['terms'] if literal(inputs, ref))
    modular = total % 2**case['width']
    good = all(any(literal(bits, ref) for ref in row) for row in case['extra'])
    if case['kind'] == 'row':
        good = good and modular <= case['bound']
    return dict(total=total, modular=modular, accepted=good)
