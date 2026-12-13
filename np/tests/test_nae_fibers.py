"""Check ordinary NAE words, the phase tag and the three-row obstruction."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import unittest

from np.families.boolean import triple_models
from np.model import CNF
from np.reductions import decode_with_tag, encode_with_tag, recover_count
from np.research.nae_reverse.fibers import routes
from np.transforms.boolean import sat_to_nae


def profiles():
    yield CNF(0, ())
    yield CNF(0, ((),))
    yield CNF(4, ())
    yield CNF(4, ((1,), (), (-1, 2, 4)))
    yield CNF(3, ((1, 1, -2), (-2, 1), (-3, 3), (2, 2)))
    yield CNF(3, ((1,), (-1,), (2, 3)))
    yield CNF(5, ((-1, 3, 4), (3, 1, 4), (5, -2), (-5, -2), (3,)))
    yield CNF(4, ((1, 2, 3, 4),))
    yield CNF(5, ((-1, 2, 3, -4, 5), (1, -3, 4, 5)))
    yield CNF(3, ((-1, 2, -3, 2, 1, -1), (-2, -3)))
    for n in (1, 2):
        for signs in product((1, -1), repeat=n):
            yield CNF(3, (tuple((i+1)*s for i, s in enumerate(signs)),))
    clauses = [tuple((i+1)*s for i, s in enumerate(signs)) for signs in product((1, -1), repeat=3)]
    for mask in range(256):
        yield CNF(3, tuple(c for i, c in enumerate(clauses) if mask >> i & 1))


def sources(p):
    return {w for w in product((False, True), repeat=p.nvars) if p.accepts(w)}


def inventory(r, xs, mode, brute=False):
    q = r.target
    words = tuple(triple_models(q))
    ys = set(words)
    assert len(ys) == len(words)
    if brute:
        assert ys == {y for y in product((False, True), repeat=q.nvars) if q.accepts(y)}
    assert all(q.accepts(y) for y in ys)
    assert {r.decode(y) for y in ys} == xs
    assert all(r.encode(x) in ys and r.decode(r.encode(x)) == x for x in xs)
    assert (q.normalized, r.target_id) == (mode == 'exact', routes.PINNED if mode == 'exact' else routes.RAW)
    if mode == 'decision':
        assert r.counting == 'decision_only'
    else:
        expected = set(product(xs, range(1 if mode == 'exact' else 2)))
        assert len(ys) == len(expected) and recover_count(r, len(ys)) == len(xs)
        assert {encode_with_tag(r, x, t) for x, t in expected} == ys
        assert {decode_with_tag(r, y) for y in ys} == expected
        assert all(encode_with_tag(r, *decode_with_tag(r, y)) == y for y in ys)
        assert all(int(y[0]) == decode_with_tag(r, y)[1] for y in ys)
    return ys


def shapes():
    """Recover the sixteen families without using the Lean mask constants."""
    for i in range(4):
        yield [sum(1 << x for x in range(16) if x >> i & 1 != v) for v in (0, 1, 2)] + [0]
    for i, j in combinations(range(4), 2):
        for parity in (0, 1):
            yield [sum(1 << x for x in range(16)
                       if (x >> i & 1, x >> j & 1) != (v, v ^ parity)) for v in (0, 1)] + [0]


def census():
    """One linear equation on 14 positive counts for every three-row layout."""
    stats = Counter()
    for a, b, c in combinations_with_replacement(shapes(), 3):
        patterns = {i & j & k for i, j, k in product(a, b, c) if i & j & k & 0x8001 == 0}
        columns = [tuple(m >> w & 1 for m in patterns) for w in range(1, 15)]
        stats['shapes'] += 1
        if any(not any(col) for col in columns):
            stats['missing'] += 1
        else:
            assert any(tuple(x+y for x, y in zip(l, r, strict=True)) in columns
                       for l, r in combinations_with_replacement(columns, 2))
            stats['additive'] += 1
    return dict(stats)


class NaeFiberTests(unittest.TestCase):
    def test_separators(self):
        self.assertEqual(census(), dict(shapes=816, missing=746, additive=70))

    def test_all_signed_subsets_and_boundaries(self):
        for p in profiles():
            xs = sources(p)
            for mode in routes.CONTRACTS:
                r = routes.build(p, contract=mode)
                self.assertEqual(r.predicted_size, r.target.size)
                inventory(r, xs, mode, brute=r.target.nvars <= 9)

    def test_strict_surplus_and_decision_distortion(self):
        p = CNF(3, ((1, 2, 3),))
        xs = sources(p)
        d, e, r = (routes.build(p, contract=m) for m in routes.CONTRACTS)
        self.assertEqual([len(x.target.clauses) for x in (d, e, r)], [2, 4, 4])
        self.assertEqual(e.target.clauses, r.target.clauses)
        self.assertEqual([len(inventory(x, xs, m, brute=True))
                          for x, m in zip((d, e, r), routes.CONTRACTS)], [18, 7, 14])
        decision = Counter(d.decode(y) for y in triple_models(d.target))
        self.assertEqual(set(decision.values()), {2, 4})
        with self.assertRaises(ValueError):
            recover_count(d, 18)
        with self.assertRaises(ValueError):
            recover_count(r, 7)

    def test_trivial_and_contradiction(self):
        for mode in routes.CONTRACTS:
            p = CNF(0, ())
            self.assertEqual(len(inventory(routes.build(p, contract=mode), {()}, mode)),
                             1 if mode == 'exact' else 2)
            bad = CNF(1 << 180, ((),))
            q = routes.build(bad, contract=mode).target
            self.assertEqual((q.nvars, q.clauses), (1, ((1, 1, 1),)))
            self.assertFalse(any(triple_models(q)))

    def test_long_chain(self):
        for n in range(1, 15):
            p = CNF(n, (tuple(range(1, n+1)),))
            baseline = sat_to_nae(p).target
            for mode in routes.CONTRACTS:
                r = routes.build(p, contract=mode)
                q = r.target
                self.assertEqual(q.nvars, n+1+max(0, n-2))
                self.assertEqual(len(q.clauses), 1+(1 if mode == 'decision' else 3)*max(0, n-2))
                self.assertEqual(baseline.nvars-q.nvars, int(n > 1))
                for i in range(n):
                    x = tuple(i == j for j in range(n))
                    self.assertTrue(q.accepts(r.encode(x)))
                    self.assertEqual(r.decode(r.encode(x)), x)

    def test_bad_arguments(self):
        p = CNF(4, ((1, 2, 3, 4),))
        with self.assertRaises(ValueError):
            routes.build(p, source_id='3sat')
        with self.assertRaises(ValueError):
            routes.build(p, contract='other')
        d = routes.build(p, contract='decision')
        with self.assertRaises(ValueError):
            d.encode((False,)*4)
        with self.assertRaises(ValueError):
            d.decode((False,)*d.target.nvars)
        r = routes.build(p, contract='strict_division')
        for tag in (-1, 2, True, 0.0):
            with self.assertRaises(ValueError):
                encode_with_tag(r, (True,)*4, tag)
