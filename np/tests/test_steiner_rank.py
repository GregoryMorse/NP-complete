"""Ordinary Steiner edge sets, including trees outside the star image."""

from collections import Counter
from dataclasses import replace
from itertools import combinations_with_replacement, product
import unittest

from np.classic import ExactCover
from np.families.steiner import cover_network_models
from np.reductions import decode_with_tag, encode_with_tag, recover_count
from np.research.steiner.compact import reweight
from np.research.steiner.rank import routes


def profiles():
    for u in range(4):
        rows = [tuple(e for e in range(u) if i >> e & 1) for i in range(1 << u)]
        for t in range(4):
            for sets in combinations_with_replacement(rows, t):
                yield ExactCover(u, sets)


def sources(p):
    return {x for x in product((False, True), repeat=len(p.sets)) if p.accepts(x)}


def masks(q):
    return {y for y in product((False, True), repeat=len(q.weights)) if q.accepts(y)}


def inventory(r, xs, mode, *, exhaustive=False):
    q = r.target
    view = routes.cover_view(q)
    if view is None:
        assert mode == 'decision' and len(q.weights) <= 16
        ys = masks(q)
    else:
        trees = tuple(cover_network_models(view))
        ys = set(trees)
        assert len(trees) == len(ys)
        if exhaustive:
            assert masks(q) == ys
    assert all(q.accepts(y) and r.decode(y) in xs for y in ys)
    assert bool(xs) == bool(ys) and all(r.encode(x) in ys for x in xs)
    if mode == 'decision':
        assert r.counting == 'decision_only'
    else:
        expected = set(product(xs, range(2 if mode == 'strict_division' else 1)))
        assert len(ys) == len(expected) and recover_count(r, len(ys)) == len(xs)
        assert {encode_with_tag(r, x, t) for x, t in expected} == ys
        assert {decode_with_tag(r, y) for y in ys} == expected
        assert all(encode_with_tag(r, *decode_with_tag(r, y)) == y for y in ys)
    return ys


def census():
    stats = Counter()
    for p in profiles():
        xs = sources(p)
        stats['profiles'] += 1
        stats['covers'] += len(xs)
        stats['negative'] += not xs
        for mode in routes.CONTRACTS:
            r = routes.build(p, contract=mode)
            q = r.target
            ys = inventory(r, xs, mode, exhaustive=True)
            stats[mode+'_masks'] += 1 << len(q.weights)
            stats[mode+'_trees'] += len(ys)
            if mode == 'decision':
                stats['decision_surplus'] += len(ys) > len(xs)
            if mode == 'exact':
                if routes.parameters(p, mode) is None:
                    stats['sparse'] += 1
                else:
                    old = reweight(q, p.universe, p.universe)
                    stats['smaller_on_supported'] += (
                        q.parameters['integer_payload_bits'] < old.parameters['integer_payload_bits'])
    return dict(stats)


def family(u, d, b):
    rows = [tuple(range(d))]
    for i in range(u):
        rows.append(((0,) if i == b else ()) + ((i,) if d <= i else ()))
    return ExactCover(u, tuple(rows))


class SteinerRankTests(unittest.TestCase):
    def test_complete_edge_masks(self):
        stats = census()
        self.assertEqual(stats['profiles'], 214)
        self.assertEqual(stats['exact_trees'], stats['covers'])
        self.assertEqual(stats['strict_division_trees'], 2*stats['covers'])
        self.assertGreater(stats['decision_surplus'], 0)
        self.assertGreater(stats['smaller_on_supported'], 0)

    def test_lower_bounds(self):
        for u in range(1, 6):
            for d in range(1, u+1):
                rigid = family(u, d, u)
                q = routes.build(rigid).target
                for c in range(d+1):
                    at = reweight(q, u, c)
                    self.assertEqual(len(masks(at)), len(sources(rigid)))
                    self.assertFalse(masks(replace(at, budget=at.budget-1)))
                for b in (0, d) if 1 < d < u else (0,):
                    p = family(u, d, b)
                    r = routes.build(p)
                    extra = tuple(e != (0, 1) for e in r.target.graph.edges)
                    self.assertFalse(r.target.accepts(extra))
                    xs = sources(p)
                    self.assertEqual(bool(xs), b == 0)
                    for c in range(d):
                        at = reweight(r.target, u, c)
                        self.assertTrue(at.accepts(extra))
                        self.assertNotIn(extra, {r.encode(x) for x in xs})
                        self.assertGreater(len(masks(at)), len(xs))

    def test_counts_separate(self):
        p = ExactCover(1, ((0,), (0,)))
        xs = sources(p)
        counts = [len(inventory(routes.build(p, contract=mode), xs, mode, exhaustive=True))
                  for mode in routes.CONTRACTS]
        self.assertEqual([len(xs)] + counts, [2, 4, 2, 4])
        # The same (u,d) gives a different native ratio with one row.
        self.assertEqual(len(masks(routes.build(ExactCover(1, ((0,),)), contract='decision').target)), 1)

    def test_sparse_and_empty(self):
        for mode in routes.CONTRACTS:
            p = ExactCover(1 << 250, ((), (3, 5)))
            q = routes.build(p, contract=mode).target
            self.assertEqual((q.graph.nvertices, q.terminals, q.weights, q.budget), (2, (0, 1), (), 0))
            self.assertFalse(q.accepts(()))
            empty = routes.build(ExactCover(0, ((), ())), contract=mode)
            self.assertEqual(len(masks(empty.target)), 8 if mode == 'strict_division' else 4)

    def test_reject_edits_and_malformed_words(self):
        p = ExactCover(3, ((0, 1), (2,)))
        r = routes.build(p, contract='strict_division')
        q = r.target
        self.assertEqual(routes.cover_view(q)[1], ((), (0, 1), (2,)))
        for i in range(len(q.weights)):
            weights = list(q.weights)
            weights[i] ^= 1
            self.assertIsNone(routes.cover_view(replace(q, weights=tuple(weights))))
        self.assertIsNone(routes.cover_view(replace(q, budget=q.budget-1)))
        self.assertIsNone(routes.cover_view(replace(q, terminals=q.terminals[1:])))
        for tag in (-1, 2, True, 0.0):
            with self.assertRaises(ValueError):
                r.encode_tagged((True, True), tag)
        with self.assertRaises(ValueError):
            r.encode((False, True))
        with self.assertRaises(ValueError):
            r.decode((False,)*len(q.weights))
        with self.assertRaises(ValueError):
            recover_count(r, 3)
        with self.assertRaises(ValueError):
            routes.build(p, contract='other')
        with self.assertRaises(ValueError):
            routes.through_prefix(r)

    def test_integer_fields(self):
        for n in (3, 4, 7, 8, 15, 16, 31, 32):
            p = ExactCover(n, tuple((i,) for i in range(n)))
            for mode in routes.CONTRACTS:
                q = routes.build(p, contract=mode).target
                m = 2*n+int(mode == 'strict_division')
                budget = n if mode == 'decision' else 2*n
                self.assertEqual((len(q.weights), q.budget, q.weight_bits), (m, budget, 1))
                self.assertEqual(q.parameters['integer_payload_bits'], m+budget.bit_length())
                self.assertLess(q.parameters['integer_payload_bits'],
                                reweight(q, n, n).parameters['integer_payload_bits'])
