"""Count extensions on correlated one-true inputs, including raw target masks."""

from collections import Counter
from dataclasses import replace
from itertools import permutations, product
import unittest

from np.families.boolean import TripleFormula
from np.families.set_matching import models
from np.reductions import decode_with_tag, encode_with_tag
from np.research.matching_choices.routes import build
from np.tests.test_matching_choices import fixtures


def profiles():
    """Exhaust all nonempty color subsets. Each of the six ports must occur."""
    picks = tuple(permutations((1, 2, 4)))
    worlds = tuple(product((0, 1), repeat=3))
    ways = {(x, y, z): sum(bool(x & i and y & j and z & k) for i, j, k in picks)
            for x, y, z in product(range(1, 8), repeat=3)}
    counts = Counter()
    for slots in product(range(1, 8), repeat=6):
        result = [ways[slots[i], slots[2+j], slots[4+k]] for i, j, k in worlds]
        if all(bool(v) == (sum(w) == 1) for w, v in zip(worlds, result)):
            counts[sum(x.bit_count() for x in slots), tuple(result[i] for i in (4, 2, 1))] += 1
    return counts


def joint_minima(tables):
    """Compare every pair of admissible tables on every nonempty support."""
    worlds = tuple(product(range(3), repeat=2))
    choices = [(a+b, tuple(x[i]*y[j] for i, j in worlds))
               for (a, x), (b, y) in product(tables, repeat=2)]
    minima = Counter()
    for mask in range(1, 1 << len(worlds)):
        support = [i for i in range(len(worlds)) if mask >> i & 1]
        fixed = any(len({worlds[i][j] for i in support}) == 1 for j in (0, 1))
        strict = min(cost for cost, counts in choices if min(counts[i] for i in support) > 1)
        two = min(cost for cost, counts in choices if all(counts[i] == 2 for i in support))
        minima[fixed, strict, two] += 1
    return minima


EXAMPLE = TripleFormula(5, ((1, 2, 3), (1, 2, 4), (3, 4, 5)), 'positive-1-in-3sat')


def raw_trials(p):
    """Try each selective table. Enumerating all solutions here is a test oracle."""
    answers = [w for w in product((False, True), repeat=p.nvars) if p.accepts(w)]
    for j, clause in enumerate(p.clauses):
        front = replace(p, clauses=(clause, *p.clauses[:j], *p.clauses[j+1:]))
        full = build(front, contract='strict_division')
        for i, literal in enumerate(clause):
            # The first nine rows are ordered by position, then by X color.
            drop = 3*i+2
            triples = full.target.triples
            assert triples[drop][:2] == (2, i)
            reduced = replace(full.target, triples=triples[:drop]+triples[drop+1:])
            actual = set(models(reduced))
            lifted = {w[:drop]+(False,)+w[drop:] for w in actual}
            expected = {y for w in answers for tag in (0, 1)
                        if not (y := encode_with_tag(full, w, tag))[drop]}
            assert expected == lifted
            counts = Counter(decode_with_tag(full, y)[0] for y in lifted)
            assert counts == {w: 1+int(w[abs(literal)-1] == (literal > 0)) for w in answers}
            yield j, i, len(answers), len(actual)


class MatchingCorrelations(unittest.TestCase):
    def test_joint_minima(self):
        tables = profiles()
        self.assertEqual(tables, {(7, (1, 1, 1)): 18, (8, (2, 1, 1)): 6,
                                  (8, (1, 2, 1)): 6, (8, (1, 1, 2)): 6, (9, (2, 2, 2)): 3})
        self.assertEqual(joint_minima(tables), {(True, 15, 15): 33, (False, 16, 16): 478})

    def test_real_matchings(self):
        checked = Counter()
        for p in fixtures():
            for _, _, before, after in raw_trials(p):
                checked['layouts'] += 1
                checked['masks'] += after
                checked['strict'] += bool(before and after == 2*before)
        self.assertEqual(dict(checked), {'layouts': 25626, 'masks': 21264, 'strict': 3659})

    def test_forced_by_other_clauses(self):
        trials = list(raw_trials(EXAMPLE))
        self.assertEqual(len(trials), 9)
        self.assertEqual([row for row in trials if row[3] == 2*row[2]], [(2, 2, 2, 4)])
        self.assertIn((0, 0, 2, 3), trials)
        self.assertIn((2, 0, 2, 2), trials)
