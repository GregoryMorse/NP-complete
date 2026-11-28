"""Finite seeded-word inventory and independent integer/size reference data."""
from itertools import product

from np.circuits import CircuitCNF
from np.encodings.weighted_words import emit


def cases():
    result = []
    seen = set()

    def add(n, terms, width, bound, label):
        terms = tuple(terms)
        key = n, terms, width, bound
        if key in seen:
            return
        seen.add(key)
        result.append(dict(id=f'seed/{len(result):04d}', n=n,
                           terms=[list(term) for term in terms], width=width, bound=bound, label=label))

    for n in range(2):
        literals = tuple(range(1, n+2))+tuple(range(-n-1, 0))
        for q in range(3):
            for terms in product(tuple(product(literals, range(3))), repeat=q):
                for width in range(3):
                    for bound in range(2**width):
                        add(n, terms, width, bound, 'complete-small-modular')
    for n in (2, 3):
        for terms in ((), ((1, 0),), ((-n, 3),), ((1, 1), (-1, 2)),
                      ((n+1, 1), (-n-1, 2)), ((n, 3), (1, 2), (-n, 1)),
                      ((1, 2), (-n-1, 3), (n+1, 0))):
            for width in range(4):
                for bound in range(2**width):
                    add(n, terms, width, bound, 'free-aliased-signed-three-term')
    for width in (3, 7, 65, 128, 129):
        for n in (0, 2):
            for terms in ((), ((n+1, 1 << (width-1)),),
                          ((-n-1, 2**width-1), (n+1, 1)),
                          ((-n-1, 2**width+1), (n+1, 2))):
                for bound in (0, 2**(width-1), 2**width-1):
                    add(n, terms, width, bound, 'wide-word-and-overflow')
    return result


def native(case, *, reference=False):
    c = CircuitCNF(case['n'])
    if reference:
        word = (c.false,) * case['width']
        for literal, coefficient in case['terms']:
            addend = tuple(literal if coefficient >> i & 1 else c.false for i in range(case['width']))
            word = c.add_words(word, addend)
    else:
        word = emit(c, case['terms'], case['width'])
    c.at_most_constant(word, case['bound'])
    return c, word


def value(case, bits):
    extended = tuple(bits)+(False,)
    return sum(coefficient for literal, coefficient in case['terms']
               if extended[abs(literal)-1] == (literal > 0))


def parameters(case, division=False):
    n, width, q = case['n'], case['width'], len(case['terms'])
    additions = max(q-1, 0)
    gates = max(width-1, 0)
    zeros = width-case['bound'].bit_count()
    maximum = 3 if width*additions+gates else 2 if zeros else 0
    return dict(N=n+1+3*width*additions+gates+division,
                M=1+10*width*additions+3*gates+zeros,
                L=1+30*width*additions+7*gates+2*zeros,
                K=max(1, maximum), additions=additions, G=gates, Z=zeros,
                factor=2 if division else 1)
