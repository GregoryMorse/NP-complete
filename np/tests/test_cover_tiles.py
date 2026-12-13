"""Ordinary cover masks, independent column search and all signed ternary subsets."""

from collections import Counter
from itertools import combinations_with_replacement, product
import unittest

from np.classic import CoverSize, brute_witnesses, threecnf_to_exact_cover
from np.families.exact_cover import models
from np.model import CNF
from np.reductions import decode_with_tag, encode_with_tag, recover_count
from np.research.exact_cover_columns.tiles import routes


def profiles():
    yield CNF(0, ())
    yield CNF(0, ((),))
    yield CNF(4, ())
    yield CNF(4, ((1,), (), (-1, 2, 4)))
    yield CNF(3, ((1, 1, -2), (-2, 1), (-3, 3), (2, 2)))
    yield CNF(3, ((1,), (-1,), (2, 3)))
    yield CNF(5, ((-1, 3, 4), (3, 1, 4), (5, -2), (-5, -2), (3,)))
    for n in (1, 2):
        for signs in product((1, -1), repeat=n):
            yield CNF(3, (tuple((i+1)*s for i, s in enumerate(signs)),))
    clauses = [tuple((i+1)*s for i, s in enumerate(signs)) for signs in product((1, -1), repeat=3)]
    for mask in range(256):
        yield CNF(3, tuple(c for i, c in enumerate(clauses) if mask >> i & 1))


def sources(p):
    return {w for w in product((False, True), repeat=p.nvars) if p.accepts(w)}


def inventory(r, xs, mode):
    ys = tuple(models(r.target))
    assert len(ys) == len(set(ys))
    assert {r.decode(y) for y in ys} == xs
    assert all(r.decode(r.encode(x)) == x and r.encode(x) in ys for x in xs)
    if mode == 'decision':
        assert r.counting == 'decision_only'
    else:
        tags = range(2 if mode == 'strict_division' else 1)
        expected = {(x, t) for x in xs for t in tags}
        assert len(ys) == len(expected)
        assert recover_count(r, len(ys)) == len(xs)
        assert {encode_with_tag(r, x, t) for x, t in expected} == set(ys)
        assert {decode_with_tag(r, y) for y in ys} == expected
        assert all(decode_with_tag(r, encode_with_tag(r, x, t)) == (x, t) for x, t in expected)
    return ys


def census():
    """Unordered helper signatures with numbered ports, all eight missing demands.

    Search a fourth column with zero or one port contact, enumerating all
    helper subsets. At most one input literal is useful because every pair
    appears in a required word. Signatures can repeat, so masks stay indexed.
    """
    best = {}
    stats = Counter()
    for n in range(6):
        for rows in combinations_with_replacement(range(8), n):
            stats['shapes'] += 1
            if any(sum(bool(t & flag) for t in rows) < 2 for flag in (1, 2, 4)):
                continue
            groups = [[] for _ in range(8)]
            for mask in range(1 << n):
                word = 0
                for j, tile in enumerate(rows):
                    if mask >> j & 1:
                        if word & tile:
                            break
                        word |= tile
                else:
                    groups[word].append(mask)
            if sum(map(bool, groups)) < 7:
                continue
            stats['viable'] += 1
            marks = 3 + sum(t.bit_count() for t in rows)

            def record(counts, cost):
                if counts.count(0) != 1:
                    return
                values = set(counts) - {0}
                kind = 'exact' if values == {1} else 'division' if len(values) == 1 else 'decision'
                best[kind] = min(best.get(kind, cost), cost)

            record(list(map(len, groups)), (n, 3, marks))
            for subset in range(1 << n):
                for label in (0, 1, -1, 2, -2, 4, -4):
                    degree = subset.bit_count() + bool(label)
                    if degree < 3:
                        continue
                    stats['fourth'] += 1
                    counts = []
                    for word, group in enumerate(groups):
                        hit = bool(word & abs(label)) != (label < 0)
                        counts.append(sum((m & subset).bit_count() + hit == 1 for m in group))
                    record(counts, (n, 4, marks + degree))
    assert best == {'decision': (4, 3, 9), 'exact': (5, 4, 12)}, best
    return dict(stats)


class CoverTileTests(unittest.TestCase):
    def test_independent_shapes(self):
        self.assertEqual(census()['shapes'], 1287)

    def test_all_subsets_and_signs(self):
        counts = Counter()
        for p in profiles():
            xs = sources(p)
            for mode in routes.CONTRACTS:
                r = routes.build(p, contract=mode)
                actual = inventory(r, xs, mode)
                self.assertEqual(r.target.size, r.predicted_size)
                if len(r.target.sets) <= 12:
                    self.assertEqual(set(actual), set(brute_witnesses(r.target)))
                if len(p.clauses) == 1 and len(p.clauses[0]) == 3:
                    counts[mode, len(actual)] += 1
                if p.nvars == 3 and all(len(c) == 3 for c in p.clauses):
                    self.assertEqual(len(xs), 8-len(p.clauses))
        self.assertEqual(counts, {('decision', 8): 8, ('exact', 7): 8, ('strict_division', 14): 8})

    def test_direct_comparison(self):
        p = CNF(3, ((1, 2, 3),))
        old = threecnf_to_exact_cover(p)
        self.assertEqual(old.target.size, CoverSize(10, 13, 40))
        self.assertEqual({old.decode(w) for w in brute_witnesses(old.target)}, sources(p))
        self.assertEqual(routes.build(p).target.size, CoverSize(7, 11, 18))
        self.assertEqual(routes.build(p, contract='decision').target.size, CoverSize(6, 10, 15))
        self.assertEqual(routes.build(p, contract='strict_division').target.size, CoverSize(7, 12, 18))

    def test_all_eight_and_dead(self):
        full = list(profiles())[-1]
        for mode in routes.CONTRACTS:
            self.assertFalse(inventory(routes.build(full, contract=mode), set(), mode))
            for p in (CNF(0, ((),)), CNF(4, ((2,), ()))):
                r = routes.build(p, contract=mode)
                self.assertEqual(r.target.size, CoverSize(1, 0, 0))
                self.assertFalse(list(models(r.target)))

    def test_free_rows_and_tags(self):
        p = CNF(3, ((-3, 3), (1, 1)))
        r = routes.build(p, contract='strict_division')
        self.assertEqual(r.target.sets[-1], ())
        self.assertEqual(len(inventory(r, sources(p), 'strict_division')), 8)
        for t in (-1, True, 2):
            with self.assertRaises(ValueError):
                r.encode_tagged((True, False, False), t)
        with self.assertRaises(ValueError):
            r.encode((False,)*3)
        with self.assertRaises(ValueError):
            r.decode((False,)*7)
        with self.assertRaises(ValueError):
            recover_count(r, 7)

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            routes.build(CNF(4, ((1, 2, 3, 4),)))
        with self.assertRaises(ValueError):
            routes.build(CNF(0, ()), contract='unknown')
