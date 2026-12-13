"""Exhaust guard choices and verify complete signed and positive solution sets."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import unittest

from np.families.boolean import TripleFormula
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.exact_one_reverse.verify_positive_index import small_sources
from np.research.positive_bank import routes
from np.transforms.boolean import exact_one_positive


def examples():
    yield from small_sources()
    yield TripleFormula(5, ((-1, -3, -4), (-2, -3, -4)))
    yield TripleFormula(6, ((1, -2, 4), (2, -3, -4), (-6, -1, 4)))
    yield TripleFormula(6, ((1, -1, -2), (-4, -4, 3), (6, -1, 2)))


def bank_census(n, r, q):
    """Bank-only models as truth-table masks. The first r inputs own copies."""
    width = n+r+q
    labels = range(width)
    values = range(1 << width)
    all_words = (1 << len(values))-1
    signals = [sum(1 << w for w in values if w >> i & 1) for i in labels]
    rows = []
    for a, b, c in combinations_with_replacement(signals, 3):
        rows.append((a ^ b ^ c) & ~(a & b & c))
    groups = []
    intended = 0
    for word in range(1 << n):
        base = word | (((1 << r)-1) ^ (word & ((1 << r)-1))) << n
        mask = sum(1 << (base | (aux << (n+r))) for aux in range(1 << q))
        groups.append(mask)
        intended |= mask
    counts = Counter()
    for k in range(r+2):
        for tape in combinations(rows, k):
            counts['tried'] += 1
            accepted = all_words
            for row in tape:
                accepted &= row
            if accepted & ~intended:
                continue
            sizes = [(g & accepted).bit_count() for g in groups]
            if not min(sizes):
                continue
            counts['feasible'] += 1
            counts['strict'] += min(sizes) >= 2
            counts['exact'] += max(sizes) == 1
            counts['double'] += min(sizes) == max(sizes) == 2
            if k < r+1 or q < 2 or (min(sizes) >= 2 and q < 3):
                raise AssertionError((n, r, q, k, sizes))
    return counts


def census():
    totals = Counter()
    for n, r in ((1, 1), (2, 1), (2, 2)):
        for q in range(4):
            observed = bank_census(n, r, q)
            if bool(observed['exact']) != (q == 2) or bool(observed['double']) != (q == 3):
                raise AssertionError((n, r, q, observed))
            totals.update(observed)
    return dict(totals)


def inventory(p):
    return {w for w in product((False, True), repeat=p.nvars) if p.accepts(w)}


class PositiveBankTests(unittest.TestCase):
    def test_arbitrary_positive_guard_tapes(self):
        self.assertEqual(census(), dict(tried=140103, feasible=24, strict=18, exact=6, double=18))

    def test_complete_target_inventories(self):
        improved = 0
        for p in examples():
            xs = inventory(p)
            old = exact_one_positive(p).target
            exact = routes.build(p)
            decision = routes.build(p, contract='decision')
            self.assertEqual(decision.target, exact.target)
            self.assertLessEqual(exact.target.nvars, old.nvars)
            self.assertLessEqual(len(exact.target.clauses), len(old.clauses))
            improved += exact.target.nvars < old.nvars
            _, mixed = routes.polarities(p)
            for phase in product((False, True), repeat=p.nvars):
                negatives = {abs(x) for row in p.clauses for x in row if (x < 0) != phase[abs(x)-1]}
                self.assertTrue(mixed <= negatives)
            for d, r in ((1, exact), (2, routes.build(p, contract='strict_division'))):
                q = r.target
                self.assertTrue(q.positive and q.exact_one)
                self.assertEqual(q.size, r.predicted_size)
                self.assertEqual((q.nvars, len(q.clauses), q.parameters['L']),
                                 routes.dimensions(p.nvars, len(p.clauses), len(mixed), strict=d == 2))
                self.assertEqual(count_factor(r), d)
                ys = inventory(q)
                self.assertEqual(len(ys), d*len(xs))
                self.assertEqual(recover_count(r, len(ys)), len(xs))
                pairs = set(product(xs, range(d)))
                self.assertEqual({encode_with_tag(r, w, t) for w, t in pairs}, ys)
                self.assertEqual({decode_with_tag(r, y) for y in ys}, pairs)
                if d == 1:
                    self.assertEqual({decision.encode(w) for w in xs}, ys)
                    self.assertEqual({decision.decode(y) for y in ys}, xs)
        self.assertEqual(improved, 1440)

    def test_zero_and_mixed(self):
        empty = routes.build(TripleFormula(0, ()), contract='strict_division')
        self.assertEqual(inventory(empty.target), {(False,), (True,)})
        self.assertEqual(empty.target.clauses, ())
        p = TripleFormula(3, ((-1, -2, -3),))
        self.assertEqual(routes.build(p).target.clauses, ((1, 2, 3),))
        self.assertEqual(routes.build(p).encode((True, False, True)), (False, True, False))
        mixed = TripleFormula(3, ((-1, -2, -3), (1, -2, -3)))
        self.assertEqual(routes.polarities(mixed), ({2, 3}, {1}))
        self.assertEqual(routes.build(mixed).target.clauses,
                         ((5, 5, 6), (1, 4, 5), (4, 2, 3), (1, 2, 3)))
        self.assertFalse(inventory(routes.build(mixed).target))

    def test_reject_invalid(self):
        with self.assertRaises(ValueError):
            routes.build(TripleFormula(1, (), 'positive-1-in-3sat'))
        with self.assertRaises(ValueError):
            routes.build(TripleFormula(0, ()), contract='unknown')
        r = routes.build(TripleFormula(0, ()), contract='strict_division')
        for action in (lambda: r.encode_tagged((), 2), lambda: r.encode((False,)), lambda: r.decode(())):
            with self.assertRaises(ValueError):
                action()
