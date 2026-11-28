"""Complete small circuit and CNF-suffix cases with independent truth oracles."""
from itertools import product

from np.circuits import CircuitCNF
from np.model import CNF
from np.testing.cell_widths import normalized_formula


def sum_cases():
    result = []
    for constant in (False, True):
        for n in range(4):
            count = n+constant
            literals = tuple(range(1, count+1))+tuple(range(-count, 0))
            for inputs in product(literals, repeat=3):
                for extra in ([], [[]]):
                    result.append(dict(id=f'sum/{len(result):04d}', n=n, constant=constant,
                                       inputs=list(inputs), extra=extra, label='complete-signed-aliased'))
            if n:
                for row in ([1], [-n], [1, 1], [1, -1]):
                    result.append(dict(id=f'sum/{len(result):04d}', n=n, constant=constant,
                                       inputs=[1, -n, 1], extra=[row], label='source-assertion'))
    cube = [list(i+1 if bit else -i-1 for i, bit in enumerate(word)) for word in product((False, True), repeat=3)]
    for omitted in range(-1, 8):
        rows = cube if omitted < 0 else cube[:omitted]+cube[omitted+1:]
        result.append(dict(id=f'sum/{len(result):04d}', n=3, constant=False, inputs=[1, 2, 3],
                           extra=rows, label='cube8' if omitted < 0 else 'cube7'))
    return result


def slice_cases():
    result = []

    def add(n, boundary, rows, label):
        result.append(dict(id=f'slice/{len(result):04d}', n=n, b=boundary,
                           clauses=[list(row) for row in rows], label=label))

    for n in range(3):
        for mask in range(2**(3**n)):
            for boundary in range(n+1):
                add(n, boundary, normalized_formula(n, mask), 'complete-normalized')
    for n in (3, 4):
        for boundary in range(n+1):
            for rows in ((), ((),), ((1, 1, -1),), ((n, -n, n),), ((1, -n), (n, 1, 1)),
                         ((1, 2, 3), (-1, -2, -3)), ((1,), (-1,))):
                add(n, boundary, rows, 'raw-signed-boundary')
    exact = canonical(False)
    strict = canonical(True)
    for f in (exact, strict, CNF(6, strict.clauses+((-1, 6),))):
        add(f.nvars, 4, f.clauses, 'retained-parity')
    return result


def native(case):
    c = CircuitCNF(case['n'], constant=case['constant'])
    out = c.sum_bit(*case['inputs'])
    for row in case['extra']:
        c.clause(row)
    return c, out


def source_truth(case, bits):
    return all(any(bits[abs(lit)-1] == (lit > 0) for lit in row) for row in case['extra'])


def sum_truth(case, bits):
    word = tuple(bits)+((False,) if case['constant'] else ())
    return bool(sum(word[abs(lit)-1] == (lit > 0) for lit in case['inputs']) % 2)


def canonical(division):
    c = CircuitCNF(3, constant=False)
    c.sum_bit(1, 2, 3)
    f = c.finish()
    rename = {4: 5, 5: 4}
    rows = tuple(tuple((1 if lit > 0 else -1)*rename.get(abs(lit), abs(lit)) for lit in row) for row in f.clauses)
    return CNF(5+division, rows)


def cell_parameters(case, division=False):
    return dict(N=case['n']+case['constant']+2+division,
                M=int(case['constant'])+8+len(case['extra']),
                L=int(case['constant'])+24+sum(map(len, case['extra'])), K=3, factor=2 if division else 1)
