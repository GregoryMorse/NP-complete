"""Exhaust every local table, then count complete matchings independently."""

from collections import Counter
from itertools import permutations, product
import unittest

from np.families.boolean import TripleFormula
from np.families.set_matching import count, matching_oracle, models
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.matching_choices.routes import build


def census():
    """Each of three positions gets arbitrary false and true color sets."""
    picks = tuple(permutations((1, 2, 4)))
    worlds = tuple(product((0, 1), repeat=3))
    ways = {(x, y, z): sum(bool(x & i and y & j and z & k) for i, j, k in picks)
            for x, y, z in product(range(8), repeat=3)}
    counts = Counter()
    for table in product(range(8), repeat=6):
        result = [ways[table[a], table[2+b], table[4+c]] for a, b, c in worlds]
        if all(bool(v) == (sum(w) == 1) for v, w in zip(result, worlds)):
            cost = sum(x.bit_count() for x in table)
            positive = set(result) - {0}
            counts[cost, tuple(sorted(positive))] += 1
    return counts


def fixtures():
    for n in range(5):
        yield TripleFormula(n, ())
    for row in product((1, -1, 2, -2, 3, -3), repeat=3):
        yield TripleFormula(3, (row,))
    for kind, alphabet in (('1-in-3sat', (1, -1, 2, -2)), ('positive-1-in-3sat', (1, 2))):
        for rows in product(product(alphabet, repeat=3), repeat=2):
            yield TripleFormula(2, rows, kind)
    yield TripleFormula(5, ((-2, 4, 3), (2, -4, 3), (3, -3, -4)))
    yield TripleFormula(6, ((3, 5, 2), (1, 4, 3), (3, 3, 4)), 'positive-1-in-3sat')


class MatchingChoices(unittest.TestCase):
    def test_all_tables(self):
        self.assertEqual(census(), {(7, (1,)): 18, (8, (1, 2)): 18, (9, (2,)): 3})

    def test_matching_inventory(self):
        observed = Counter()
        for p in fixtures():
            src = [w for w in product((False, True), repeat=p.nvars) if p.accepts(w)]
            for mode in ('decision', 'exact', 'strict_division'):
                r = build(p, contract=mode)
                q = r.target
                actual = set(models(q))
                self.assertEqual(count(q), len(actual))
                if q.part_size <= 4:
                    self.assertEqual(actual, set(matching_oracle(q)))
                m = len(p.clauses)
                free = p.nvars-len({abs(x) for row in p.clauses for x in row})
                strict = mode == 'strict_division'
                u = 0 if mode == 'decision' else free+int(strict and not m)
                self.assertEqual(q.part_size, 3*m+2*u)
                self.assertEqual(len(q.triples), 7*m+4*u+2*int(strict and m>0))
                self.assertEqual(bool(src), bool(actual))
                if mode == 'decision':
                    self.assertEqual({r.encode(w) for w in src}, actual)
                    self.assertTrue(all(r.decode(y) in src for y in actual))
                else:
                    self.assertEqual(count_factor(r), 1+int(strict))
                    pairs = set(product(src, range(1+int(strict))))
                    self.assertEqual({encode_with_tag(r, w, t) for w, t in pairs}, actual)
                    self.assertEqual({decode_with_tag(r, y) for y in actual}, pairs)
                    self.assertEqual(recover_count(r, len(actual)), len(src))
                    self.assertEqual(len(actual) > len(src), bool(src) and strict)
                observed[mode, bool(actual)] += 1
        self.assertEqual(sum(observed.values()), 3*4383)
        self.assertEqual(len(observed), 6)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            build(TripleFormula(3, ((1, 2, 3),), 'nae-3sat'))
        r = build(TripleFormula(3, ((1, 2, 3),)), contract='strict_division')
        with self.assertRaises(ValueError):
            r.encode_tagged((True, False, False), 2)
        with self.assertRaises(ValueError):
            r.decode((False,)*9)
        with self.assertRaises(ValueError):
            r.encode((False,)*3)
