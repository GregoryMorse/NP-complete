"""Use the short 3-CNF chain on explicitly pair-guarded wide clauses."""

from dataclasses import replace
from itertools import combinations

from np.reductions import cnf_to_3cnf


def has_pair_guards(formula):
    """Every pair of occurrences in a wide row has its binary mutex."""
    pairs = {tuple(sorted(row)) for row in formula.clauses if len(row) == 2}
    return all(tuple(sorted((-a, -b))) in pairs
               for row in formula.clauses if len(row) > 3
               for a, b in combinations(row, 2))


def build(formula):
    """Return a bijection on guarded formulas, using R02D's shorter tape."""
    if not has_pair_guards(formula):
        raise ValueError('each wide clause needs a binary mutex for every pair of occurrences')
    split = cnf_to_3cnf(formula, parsimonious=False)

    def encode(word):
        if not formula.accepts(word):
            raise ValueError('expected a satisfying source assignment')
        auxiliary = []
        for row in formula.clauses:
            if len(row) <= 3:
                continue
            seen = word[abs(row[0]) - 1] == (row[0] > 0)
            for literal in row[1:-2]:
                seen = seen or word[abs(literal) - 1] == (literal > 0)
                auxiliary.append(seen)
        return (*word, *auxiliary)

    return replace(split, id='guarded-short-3sat', counting='bijective', encode=encode)
