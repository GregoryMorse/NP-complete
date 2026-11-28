"""A retained Boolean-table reference for literal occurrences of width at most three."""
from itertools import product

from np.families.csp import FiniteCSP


def direct_tables(source, *, tag=False):
    if not source.is_3cnf:
        raise ValueError("the direct table reference requires width at most three")
    tables = []
    for clause in source.clauses:
        scope = tuple(dict.fromkeys(abs(literal) - 1 for literal in clause))
        positions = {variable: index for index, variable in enumerate(scope)}
        tests = tuple((positions[abs(literal) - 1], int(literal > 0)) for literal in clause)
        accepted = tuple(word for word in product((0, 1), repeat=len(scope))
                         if any(word[index] == value for index, value in tests))
        tables.append((scope, accepted))
    return FiniteCSP(((0, 1),) * (source.nvars + int(tag)), tuple(tables))
