"""A direct first-true binary table layout for signed clauses."""
from itertools import product

from np.families.csp import FiniteCSP
from np.reductions import Reduction


def row_tables(clause, hidden, copies=1):
    """Return normalized binary tables with a single witness coordinate."""
    arity = len(clause)
    tables = []
    for position, literal in enumerate(clause):
        hot_value = int(literal > 0)
        rows = tuple(
            (value, first * copies + tag)
            for first in range(arity)
            for value in ((1-hot_value,) if position < first else
                          (hot_value,) if position == first else (0, 1))
            for tag in range(copies)
        )
        tables.append(((abs(literal)-1, hidden), rows))
    return tuple(tables)


def reduce_cnf(source):
    domains = [(0, 1)] * source.nvars
    tables = []
    selectors = []
    for raw in source.clauses:
        clause = tuple(dict.fromkeys(raw))
        if any(-literal in clause for literal in clause):
            continue
        # With tautologies removed, each signed position has a distinct ID.
        if len(clause) <= 2:
            scope = tuple(abs(literal)-1 for literal in clause)
            values = tuple(int(literal > 0) for literal in clause)
            rows = tuple(row for row in product((0, 1), repeat=len(clause))
                         if any(a == b for a, b in zip(row, values)))
            tables.append((scope, rows))
        else:
            hidden = len(domains)
            domains.append(tuple(range(len(clause))))
            tables.extend(row_tables(clause, hidden))
            selectors.append(clause)
    target = FiniteCSP(tuple(domains), tuple(tables), "binary-csp")

    def encode(word):
        if not source.accepts(word):
            raise ValueError("expected a satisfying source assignment")
        return tuple(map(int, word)) + tuple(next(i for i, literal in enumerate(clause)
            if word[abs(literal)-1] == (literal > 0)) for clause in selectors)

    def decode(word):
        if not target.accepts(word):
            raise ValueError("expected a valid table assignment")
        result = tuple(map(bool, word[:source.nvars]))
        if not source.accepts(result):
            raise AssertionError("decoded source failed the clause checks")
        return result

    return Reduction("first-true-star", "sat", "binary-csp", source, target, "bijective",
                     target.size, decode, encode)
