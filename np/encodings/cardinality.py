"""Polynomial exact cardinality forms, with unique auxiliary extensions."""

from functools import lru_cache
from itertools import combinations
from math import comb
from .binary_domains import upper_bound_clauses

ENCODINGS = ("auto", "binary", "unary", "direct")


def binary(logic, literals, bound):
    words = [((literal,), 1) for literal in literals]
    while len(words) > 1:
        merged = []
        for j in range(0, len(words), 2):
            if j + 1 == len(words):
                merged.append(words[j])
                continue
            (a, na), (b, nb) = words[j : j + 2]
            width = (na + nb).bit_length()
            carry = logic.false
            result = []
            for i in range(width):
                x = a[i] if i < len(a) else logic.false
                y = b[i] if i < len(b) else logic.false
                parity = logic.xor(x, y)
                result.append(logic.xor(parity, carry))
                if i + 1 < width:
                    carry = logic.or_(logic.and_(x, y), logic.and_(parity, carry))
            merged.append((tuple(result), na + nb))
        words = merged
    for clause in upper_bound_clauses(words[0][0], bound):
        logic.clause(clause)


def unary(logic, literals, bound):
    previous = (logic.true,)
    for i, literal in enumerate(literals):
        if len(previous) > bound:
            logic.clause((-previous[bound], -literal))
        if i + 1 == len(literals):
            break
        current = [logic.true]
        for j in range(1, min(bound, i + 1) + 1):
            old = previous[j] if j < len(previous) else logic.false
            current.append(logic.or_(old, logic.and_(previous[j - 1], literal)))
        previous = tuple(current)


def direct(logic, literals, bound):
    for group in combinations(literals, bound + 1):
        logic.clause(tuple(-x for x in group))


@lru_cache(None)
def choose(n, bound, width_three, requested):
    if requested not in ENCODINGS:
        raise ValueError("unknown cardinality encoding")
    if requested != "auto" and requested != "direct":
        return requested
    direct_allowed = comb(n, bound + 1) <= max(1, n * n)
    if requested == "direct" and direct_allowed:
        return "direct"
    from .functional import ArithmeticCircuit
    from .logic import Logic

    candidates = []
    for name in ("binary", "unary") + (("direct",) if direct_allowed else ()):
        c = ArithmeticCircuit(n, constant=True, width_three=width_three)
        globals()[name](Logic(c), tuple(range(1, n + 1)), bound)
        q = c.parameters
        candidates.append(((q["L"], q["n"], q["m"], q["k"]), name))
    return min(candidates)[1]


def upper(logic, literals, bound, *, encoding="auto"):
    if encoding not in ENCODINGS:
        raise ValueError("unknown cardinality encoding")
    literals = tuple(literals)
    if bound < 0:
        logic.clause(())
        return
    if bound >= len(literals):
        return
    if bound == 0:
        for literal in literals:
            logic.clause((-literal,))
        return
    name = choose(len(literals), bound, logic.c.width_three, encoding)
    globals()[name](logic, literals, bound)
