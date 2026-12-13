"""Count target witnesses from conflicts, independently of the compiler's maps."""

from collections import Counter
from itertools import combinations, product
from math import prod
import unittest

from np.classic import normalized_clauses, threecnf_to_independent_set
from np.model import CNF
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.local_clause_graphs.check_prefix_rows import cases
from np.research.subset_choices import routes


def examples():
    yield CNF(0, ())
    yield CNF(0, ((),))
    yield CNF(2, ((), (1,)))
    yield CNF(3, ((1, 2, 3), (-3, 1, 2), (-2,), (-2, -2)))
    yield CNF(2, ((1, -1), (-2, 2)))
    yield CNF(3, ((1, 2), (2, 3)))
    yield CNF(3, ((1,), (-1,), (2,)))
    signed = tuple(product((1, -1), (2, -2), (3, -3)))
    for n in range(9):
        yield CNF(3, signed[:n])
    for n in range(1, 4):
        for row in product((-n, 1, n), repeat=3):
            yield CNF(n, (row,), 3)


def variants(p):
    for mode in routes.CONTRACTS:
        yield mode, None
    clauses = normalized_clauses(p)
    if () not in clauses:
        for i, row in enumerate(clauses):
            if len(row) == 1:
                yield 'strict_division', i


def models(q, p, mode, clone=None):
    """Check that the partition forces transversals, then enumerate all of them."""
    if q.kind == 'set-packing':
        n = len(q.sets)
        sets = list(map(set, q.sets))
        edges = {(a, b) for a, b in combinations(range(n), 2) if sets[a] & sets[b]}
    else:
        n = q.graph.nvertices
        edges = set(q.graph.edges)
        if q.kind == 'clique':
            edges = set(combinations(range(n), 2))-edges
    flip = q.kind == 'vertex-cover'
    k = n-q.threshold if flip else q.threshold
    if n < k:
        return
    variable_blocks = p.nvars + int(mode == 'strict_division' and clone is None)
    widths = [2]*variable_blocks
    rows = normalized_clauses(p) if p.is_3cnf else routes.clauses(p)
    widths.extend(len(row)*(1+int(i == clone)) for i, row in enumerate(rows))
    assert sum(widths) == n and len(widths) == k
    masks = [0]*n
    for a, b in edges:
        masks[b] |= 1 << a
    blocks, start = [], 0
    for d in widths:
        block = range(start, start+d)
        assert all(pair in edges for pair in combinations(block, 2))
        blocks.append(block)
        start += d

    def visit(i, chosen):
        # Once the variable blocks are assigned, inspect every remaining
        # block before branching on any of its alternatives.
        if i == variable_blocks and any(all(masks[v] & chosen for v in block)
                                        for block in blocks[i:]):
            return
        if i == k:
            yield tuple(bool(chosen >> j & 1) != flip for j in range(n))
        else:
            for v in blocks[i]:
                if not masks[v] & chosen:
                    yield from visit(i+1, chosen | (1 << v))

    yield from visit(0, 0)


def sources(p):
    return [w for w in product((False, True), repeat=p.nvars) if p.accepts(w)]


class ChoiceTests(unittest.TestCase):
    def test_exact_and_overcount(self):
        p = CNF(3, ((1, 2, 3),))
        old = threecnf_to_independent_set(p).target
        self.assertEqual(routes.vector(old), (13, 45, 4))
        for t in routes.TARGETS:
            for mode, count in zip(routes.CONTRACTS, (12, 7, 14), strict=True):
                r = routes.build(p, t, contract=mode)
                n = routes.vector(r.target)[0]
                ys = {y for y in product((False, True), repeat=n) if r.target.accepts(y)}
                self.assertEqual(ys, set(models(r.target, p, mode)))
                self.assertEqual(len(ys), 7 if mode == 'decision' and t == 'clique' else count)
                if mode == 'decision' and t != 'clique':
                    self.assertEqual(set(Counter(map(r.decode, ys)).values()), {1, 2, 3})
                    with self.assertRaises(ValueError):
                        recover_count(r, count)
                else:
                    self.assertEqual(recover_count(r, len(ys)), 7)

    def test_raw_profiles(self):
        for p in cases():
            xs = sources(p)
            clauses = normalized_clauses(p)
            for mode, unit in variants(p):
                r = routes.build(p, contract=mode, unit=unit)
                ys = list(models(r.target, p, mode, unit))
                self.assertTrue(all(r.target.accepts(y) for y in ys))
                if mode == 'decision':
                    counts = {w: prod(sum(w[abs(a)-1] == (a > 0) for a in c) for c in clauses)
                              for w in xs}
                    self.assertEqual(Counter(map(r.decode, ys)), counts)
                    self.assertTrue(all(r.decode(r.encode(w)) == w for w in xs))
                else:
                    d = 1+int(mode == 'strict_division')
                    self.assertEqual(count_factor(r), d)
                    self.assertEqual(recover_count(r, len(ys)), len(xs))
                    pairs = set(product(xs, range(d)))
                    self.assertEqual({decode_with_tag(r, y) for y in ys}, pairs)
                    self.assertEqual({encode_with_tag(r, w, t) for w, t in pairs}, set(ys))

    def test_all_destinations(self):
        for p in examples():
            xs = sources(p)
            for t, (mode, unit) in product(routes.TARGETS, variants(p)):
                r = routes.build(p, t, contract=mode, unit=unit)
                self.assertEqual(r.predicted_size, r.target.size)
                ys = set(models(r.target, p, mode, (r.metadata or {}).get('clone')))
                self.assertEqual(set(map(r.decode, ys)), set(xs))
                self.assertTrue(all(r.target.accepts(y) for y in ys))
                if mode == 'decision':
                    self.assertTrue(all(r.encode(w) in ys for w in xs))
                else:
                    self.assertEqual(recover_count(r, len(ys)), len(xs))
                    self.assertEqual({encode_with_tag(r, w, i) for w in xs
                                      for i in range(count_factor(r))}, ys)
                    for y in ys:
                        self.assertEqual(encode_with_tag(r, *decode_with_tag(r, y)), y)

    def test_tradeoff(self):
        p = CNF(1, ((1,),))
        for unit, vector in ((None, (5, 3, 3)), (0, (4, 4, 2))):
            r = routes.build(p, contract='strict_division', unit=unit)
            self.assertEqual(routes.vector(r.target), vector)
            ys = [w for w in product((False, True), repeat=vector[0]) if r.target.accepts(w)]
            self.assertEqual(sorted(decode_with_tag(r, y) for y in ys), [((True,), 0), ((True,), 1)])
            with self.assertRaises(ValueError):
                recover_count(r, 1)
        self.assertEqual(routes.dimensions(CNF(3, ((1, 2, 3),)), 'clique', 'exact'), (9, 24, 4))
        self.assertEqual(routes.dimensions(CNF(3, ((1, 2, 3),)), 'clique', 'decision'), (9, 24, 4))

    def test_invalid_requests(self):
        p = CNF(2, ((1,), (1, 2)))
        for u in (-1, 1, 2, True):
            with self.assertRaises(ValueError):
                routes.build(p, contract='strict_division', unit=u)
        for args in (dict(contract='exact', unit=0), dict(contract='invalid'), dict(target_id='sat')):
            with self.assertRaises(ValueError):
                routes.build(p, **args)
        with self.assertRaises(ValueError):
            routes.build(CNF(4, ((1, 2, 3, 4),)))
        with self.assertRaises(ValueError):
            routes.build(CNF(1, ((), (1,))), contract='strict_division', unit=1)
        r = routes.build(p, contract='strict_division')
        for tag in (True, -1, 2):
            with self.assertRaises(ValueError):
                r.encode_tagged((True, True), tag)
        with self.assertRaises(ValueError):
            r.encode((False, True))
        with self.assertRaises(ValueError):
            r.decode(())
