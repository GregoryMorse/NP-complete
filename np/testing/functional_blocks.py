"""Small complete functional-program inventories and an arithmetic oracle."""
from itertools import product


def programs():
    result = {}
    for n in (1, 2, 3):
        literals = tuple(range(1, n+1))+tuple(range(-n, 0))
        for a, b in product(literals, repeat=2):
            result[f'half:{n}:{a}:{b}'] = n, (('half', (a, b)),)
    result.update({
        'nil0': (0, ()), 'zero0': (0, (('empty', ()),)),
        'nil2': (2, ()), 'zero2': (2, (('empty', ()),)),
        'half-full': (2, (('half', (1, -2)), ('full', (3, 4, -1)))),
        'full-half': (3, (('full', (1, -2, 3)), ('half', (5, -6)))),
        'mixed': (2, (('empty', ()), ('full', (1, -1, 2)), ('empty', ()), ('half', (-4, 5)))),
        'double-half': (1, (('half', (1, -1)), ('half', (2, -3)))),
        'double-full': (1, (('full', (1, 1, -1)), ('full', (2, 3, 4)))),
    })
    return result


def constraints(n):
    cases = {'empty': (), 'false': ((),)}
    if n:
        cases.update(positive=((1,),), negative=((-1,),), repeat=((1, 1),),
                     tautology=((1, -1, 1),), **{'last-positive': ((n,),), 'last-negative': ((-n,),)})
    if n >= 3:
        cube = tuple(tuple(i+1 if b else -(i+1) for i, b in enumerate(signs))
                     for signs in product((False, True), repeat=3))
        cases.update(cube7=cube[:7], cube8=cube)
    return cases


def cost(n, ops):
    sizes = {'empty': (0, 0, 0), 'half': (2, 6, 16), 'full': (3, 10, 30)}
    vectors = [sizes[kind] for kind, _ in ops]
    return n+sum(v[0] for v in vectors), sum(v[1] for v in vectors), sum(v[2] for v in vectors)


def interpret(source, ops):
    """Use integer addition rather than the emitted clauses or circuit gate log."""
    values = list(source)
    for kind, literals in ops:
        arguments = [int(values[abs(lit)-1] == (lit > 0)) for lit in literals]
        if kind == 'empty':
            continue
        total = sum(arguments)
        if kind == 'half':
            values.extend((bool(total % 2), bool(total // 2)))
        elif kind == 'full':
            values.extend((bool((arguments[1]+arguments[2]) % 2), bool(total % 2), bool(total // 2)))
        else:
            raise ValueError('unknown reference cell')
    return tuple(values)


def native(n, ops, old=()):
    from np.circuits import CircuitCNF
    c = CircuitCNF(n, constant=False)
    for row in old:
        c.clause(row)
    for kind, literals in ops:
        if kind == 'half':
            c.half_adder(*literals)
        elif kind == 'full':
            c.full_adder(*literals)
        elif kind != 'empty':
            raise ValueError('unknown native cell')
    return c
