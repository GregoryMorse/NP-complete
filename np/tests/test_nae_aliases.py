"""Count raw positive NAE witnesses independently of both codecs."""

from collections import Counter
from dataclasses import replace
from itertools import product
import unittest

from np.families.boolean import TripleFormula, triple_models
from np.model import CNF
from np.reductions import decode_with_tag, encode_with_tag, recover_count
from np.research.nae_reverse.aliases import routes
from np.research.nae_reverse.phase_pairs import compact_positive_nae
from np.routing import build_path
from np.tests.test_nae_fibers import sources


def raw(n, *rows):
    return TripleFormula(n, rows, 'nae-3sat')


def profiles():
    yield raw(0)
    yield raw(4)
    yield raw(1, (1, -1, 1))
    yield raw(2, (1, 1, 1), (-1, 2, 1))
    yield raw(3, (-1, 2, 3), (2, 3, 1), (-1, 2, 2), (-2, -2, 1))
    yield raw(4, (-1, -2, 3), (-1, -1, -2), (-2, 3, -4), (4, 3, 3))
    yield raw(5, (1, -1, -3), (2, 2, 3), (3, 3, 2), (-2, -3, 5))
    for row in product((-3, -2, -1, 1, 2, 3), repeat=3):
        yield raw(3, row)
    triples = [tuple(i*s for i, s in enumerate(signs, 1))
               for signs in product((1, -1), repeat=3)]
    for mask in range(256):
        yield raw(3, *(row for i, row in enumerate(triples) if mask >> i & 1))


def inventory(r, xs, mode, brute=False):
    q = r.target
    words = tuple(triple_models(q))
    ys = set(words)
    assert r.predicted_size == q.size and len(ys) == len(words)
    assert q.kind == r.target_id and all(q.accepts(y) for y in ys)
    if brute:
        assert ys == sources(q)
    assert {r.decode(y) for y in ys} == xs
    assert all(r.encode(x) in ys and r.decode(r.encode(x)) == x for x in xs)
    if mode == 'decision':
        assert r.counting == 'decision_only'
    else:
        tags = set(product(xs, range(1 if mode == 'exact' else 2)))
        assert len(ys) == len(tags) and recover_count(r, len(ys)) == len(xs)
        assert {encode_with_tag(r, x, t) for x, t in tags} == ys
        assert {decode_with_tag(r, y) for y in ys} == tags
        assert all(encode_with_tag(r, *decode_with_tag(r, y)) == y for y in ys)
    return ys


def census():
    stats = Counter()
    for p in profiles():
        q = routes.build(p).target
        old = compact_positive_nae(p).target
        stats['profiles'] += 1
        stats['negative'] += not sources(p)
        assert q.nvars <= old.nvars and len(q.clauses) <= len(old.clauses)
        stats['smaller'] += q.nvars < old.nvars
        stats['saved_labels'] += old.nvars - q.nvars
        stats['saved_rows'] += len(old.clauses) - len(q.clauses)
    return dict(stats)


class NaeAliasTests(unittest.TestCase):
    def test_signed_and_pinned(self):
        for p in profiles():
            for s in (p, replace(p, kind='normalized-nae-3sat')):
                xs = sources(s)
                for mode in routes.CONTRACTS[:2] if s.normalized else routes.CONTRACTS:
                    r = routes.build(s, contract=mode)
                    self.assertEqual(r.target.normalized, s.normalized)
                    self.assertEqual(len(inventory(r, xs, mode, brute=r.target.nvars <= 7)),
                                     len(xs) * (2 if mode == 'strict_division' else 1))

    def test_all_ordered_pairs_two_labels(self):
        triples = list(product((-2, -1, 1, 2), repeat=3))
        for a, b in product(triples, repeat=2):
            p = raw(2, a, b)
            r = routes.build(p)
            inventory(r, sources(p), 'exact')

    def test_savings_and_aliases(self):
        self.assertGreater(census()['smaller'], 0)
        self.assertEqual(routes.dimensions(raw(3, (-1, 2, 3))), (3, 1))
        self.assertEqual(routes.dimensions(raw(3, (-1, 2, 3), (1, 2, 3))), (7, 11))
        p = raw(3, (1, 1, 2), (-1, -1, 2), (2, 3, 3), (1, -2, 3))
        self.assertEqual(routes.dimensions(p), (8, 16))
        self.assertEqual(routes.build(p).target.clauses[11:13], ((1, 2, 5), (6, 2, 7)))

    def test_distortion_and_division(self):
        p = CNF(3, ((1, 2, 3),))
        prefix = build_path('3sat', (), p)
        d, e, r = (routes.through_prefix(prefix, contract=m) for m in routes.CONTRACTS)
        self.assertEqual([len(inventory(t, sources(p), m, brute=True))
                          for m, t in zip(routes.CONTRACTS, (d, e, r), strict=True)], [18, 7, 14])
        self.assertEqual(set(Counter(d.decode(y) for y in triple_models(d.target)).values()), {2, 4})
        self.assertEqual(e.target.clauses, r.target.clauses)
        self.assertEqual([e.target.kind, r.target.kind], [routes.PINNED, routes.RAW])
        with self.assertRaises(ValueError):
            recover_count(d, 18)
        with self.assertRaises(ValueError):
            recover_count(r, 7)

    def test_extra_bit_and_zero(self):
        for p in (raw(0), raw(3, (1, -2, 3)), raw(3, (-1, -1, 2), (1, 2, 3))):
            a = routes.build(p)
            b = routes.build(p, contract='strict_division')
            self.assertEqual(a.target.nvars + 1, b.target.nvars)
            self.assertEqual(a.target.clauses, b.target.clauses)
            xs = sources(p)
            self.assertTrue(xs)
            self.assertEqual(len(inventory(b, xs, 'strict_division', brute=True)), 2*len(xs))

    def test_sparse_and_invalid(self):
        n = 1 << 200
        p = raw(n, (-n, 2, 3), (n, 2, 3))
        self.assertEqual(routes.build(p).target.nvars, n+5)
        for invalid in (None, CNF(0, ()), TripleFormula(0, ())):
            with self.assertRaises(ValueError):
                routes.build(invalid)
        with self.assertRaises(ValueError):
            routes.build(p, contract='unknown')
        with self.assertRaises(ValueError):
            routes.build(replace(p, kind='normalized-nae-3sat'), contract='strict_division')
