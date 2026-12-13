"""Compile explicitly oriented three-literal SAT clauses to positive exact-one.

The caller supplies one Boolean mask per clause. Searching for the best
masks is separate from construction and may be as hard as the source.
"""

from itertools import product

from np.families.boolean import TripleFormula
from np.model import CNF
from np.reductions import Reduction
from np.research.positive_bank import routes

ONE = tuple(m for m in product((False, True), repeat=3) if sum(m) == 1)
BOTH = ONE + tuple(m for m in product((False, True), repeat=3) if sum(m) == 2)


def literal(word, x):
    return word[abs(x)-1] == (x > 0)


def phase_masks(p, word, *, both=True):
    """Check a certificate for a layout with no mixed labels."""
    if not isinstance(p, CNF) or not p.accepts(word):
        raise ValueError('expected an accepted phase assignment')
    masks = tuple(tuple(literal(word, x) for x in row) for row in p.clauses)
    if any(m not in (BOTH if both else ONE) for m in masks):
        raise ValueError('the phase assignment does not certify these layouts')
    return masks


def oriented(row, mask):
    """Move the exceptional occurrence first. The other two retain cyclic order."""
    two = sum(mask) == 2
    i = mask.index(not two)
    x, y, z = row[i:] + row[:i]
    return two, x, y, z


def fill(two, x, y, z):
    if two:
        a, b = not x and not z, not x and z
        d = z and not b
        return a, b, y and not a, d, not (a or d)
    a = not (y or z)
    b, c = not a and not y, not a and not z
    return a, b, c, not (b or c), not a and x


def signed(p, masks):
    if not isinstance(p, CNF) or any(len(row) != 3 for row in p.clauses):
        raise ValueError('requires exactly three literals per clause')
    choices = tuple(tuple(m) for m in masks)
    if len(choices) != len(p.clauses) or any(m not in BOTH or any(type(b) is not bool for b in m)
                                              for m in choices):
        raise ValueError('each clause requires a mask with one or two set bits')
    plan = tuple(oriented(row, mask) for row, mask in zip(p.clauses, choices))
    rows = []
    for i, (two, x, y, z) in enumerate(plan):
        first = p.nvars + 5*i + 1
        a, b, c, d, e = range(first, first+5)
        if two:
            rows.extend(((x, a, b), (-y, a, c), (-z, b, d), (a, d, e)))
        else:
            rows.extend(((y, a, b), (z, a, c), (b, c, d), (a, -x, e)))
    q = TripleFormula(p.nvars + 5*len(plan), tuple(rows))

    def encode(w):
        if not p.accepts(w):
            raise ValueError('invalid source witness')
        values = list(w)
        for two, x, y, z in plan:
            values.extend(fill(two, literal(w, x), literal(w, y), literal(w, z)))
        return tuple(values)

    def decode(y):
        if not q.accepts(y):
            raise ValueError('invalid signed witness')
        return tuple(y[:p.nvars])

    return Reduction('oriented-three-literal-blocks', '3sat', routes.SIGNED, p, q,
                     'bijective', q.size, decode, encode)


def build(p, masks, *, contract='exact'):
    return routes.through_prefix(signed(p, masks), contract=contract)
