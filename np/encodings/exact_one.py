"""Unique-extension exactly-one forms with a three-input terminal."""

from itertools import combinations


def emit(c, literals, *, compact=False):
    literals = tuple(literals)
    d = len(literals)
    compact = (compact or c.width_three) and d >= 4
    if not compact:
        c.clause(literals)
        for a, b in combinations(literals, 2):
            c.clause((-a, -b))
        return
    prefix = literals[0]
    for literal in literals[1:-2]:
        c.clause((-prefix, -literal))
        prefix = c.or_gate((prefix, literal))
    final = (prefix,) + literals[-2:]
    c.clause(final)
    for a, b in combinations(final, 2):
        c.clause((-a, -b))
