"""Ordinary counts, tag recovery and an independent search over graph cells."""

from collections import Counter
from itertools import combinations, product
import unittest

from np.families.color_lists import models, count
from np.families.coloring import coloring_models, count as coloring_count
from np.model import CNF
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.color_path import routes
from np.transforms.graph_maps import sat_to_precoloring


def examples():
    yield CNF(0, ())
    yield CNF(0, ((),))
    yield CNF(2, ((), (1,), ()))
    yield CNF(3, ())
    yield CNF(3, ((1,), (-1,), (1,)))
    yield CNF(3, ((-2,), (-2,)))
    yield CNF(2, ((1, -1), (-2, 2), (-2,), (1, 1)))
    yield CNF(3, ((1, 2, -3), (-1, 2, 1)))
    yield CNF(4, ((1, -2, 1, -1), (-1, 3, 4), (2,)))
    yield CNF(3, tuple(product((1, -1), (2, -2), (3, -3))))
    for n in range(1, 5):
        for signs in product((1, -1), repeat=n):
            yield CNF(n, (tuple(s*i for i, s in enumerate(signs, 1)),))
    for a, b in product((1, -1, 2, -2), repeat=2):
        yield CNF(2, ((a, b), (-b, a), (b,)))


def sources(p):
    return [w for w in product((False, True), repeat=p.nvars) if p.accepts(w)]


def inventory(r, xs, expected):
    target = r.target
    graph = r.target_id in routes.RAW + routes.NORMALIZED
    ys = tuple((coloring_models if graph else models)(target))
    total = (coloring_count if graph else count)(target)
    assert total == len(ys) == len(set(ys)) == len(xs)*expected
    assert count_factor(r) == expected
    assert recover_count(r, total) == len(xs)
    assert target.size == r.predicted_size
    pairs = set(product(xs, range(expected)))
    assert {encode_with_tag(r, x, j) for x, j in pairs} == set(ys)
    assert {decode_with_tag(r, y) for y in ys} == pairs
    for y in ys:
        assert encode_with_tag(r, *decode_with_tag(r, y)) == y
    return set(ys)


def census():
    """Enumerate every simple graph containing new edges on output and helper.

    Edges among the fixed pins and supplied inputs cannot discriminate
    outputs. Any valid such edge would hold on every input already.
    """
    pairs = [(i, j) for j in (5, 6) for i in range(j)]
    conflicts = {}
    for a, b, y in product((1, 2), (0, 1), range(3)):
        masks = []
        for m in range(3):
            word = (0, 1, 2, a, b, y, m)
            masks.append(sum(1 << k for k, (i, j) in enumerate(pairs) if word[i] == word[j]))
        conflicts[a, b, y] = masks
    stats = Counter()
    for chosen in range(1 << len(pairs)):
        stats['graphs'] += 1
        counts = []
        for (a, b, y), masks in conflicts.items():
            n = sum((mask & chosen) == 0 for mask in masks)
            if bool(n) != (y == (2 if a == 2 or b else 1)):
                break
            if n:
                counts.append(n)
        else:
            stats['valid'] += 1
            stats['exact'] += counts == [1]*4
            stats['edges'] += chosen.bit_count()
            assert {e for i, e in enumerate(pairs) if chosen >> i & 1} == {
                (0, 5), (4, 5), (3, 6), (4, 6), (5, 6)}
    return dict(stats)


class ColorPathTests(unittest.TestCase):
    def test_graph_search(self):
        self.assertEqual(census(), dict(graphs=2048, valid=1, exact=1, edges=5))

    def test_inventories(self):
        for p in examples():
            xs = sources(p)
            for target in (routes.PRE, routes.LISTS):
                for mode in routes.CONTRACTS:
                    r = routes.build(p, target, contract=mode)
                    ys = inventory(r, xs, 3 if mode == 'strict_division' else 1)
                    if r.target.graph.nvertices <= 6:
                        words = product(range(3), repeat=r.target.graph.nvertices)
                        self.assertEqual(ys, {w for w in words if r.target.accepts(w)})
            for target in routes.RAW:
                inventory(routes.build(p, target, contract='strict_division'), xs, 6)
                inventory(routes.build(p, 'normalized-'+target), xs, 1)

    def test_mixed_and_duplicate_edges(self):
        for p in examples():
            if () in p.clauses:
                continue
            rows, _, mixed = routes.ports(p)
            best = min(sum(any((x == -i if not b else x == i) for row in rows for x in row)
                           for i, b in enumerate(bits, 1))
                       for bits in product((False, True), repeat=p.nvars))
            self.assertEqual(len(mixed), best)
        self.assertEqual(routes.dimensions(CNF(3, ((1, 2, -3), (-1, 2, 1))), routes.PRE), (15, 26, 3))
        self.assertEqual(routes.dimensions(CNF(2, ((1,), (1,))), routes.PRE), (4, 3, 2))
        self.assertEqual(routes.dimensions(CNF(3, ((1, 2, 3),)), routes.PRE), (10, 14, 3))
        # A mixed pair of signed requests can cost an extra complement even for positive CNF.
        p = CNF(3, ((1, 2), (2, 3)))
        self.assertEqual(routes.ports(p)[2], (2,))

    def test_long_clause(self):
        n = 1024
        p = CNF(n, (tuple(range(1, n+1)),))
        q = routes.build(p)
        self.assertEqual(q.target.graph.nvertices, 3+n+2*(n-1))
        self.assertEqual(len(q.target.graph.edges), n+5*(n-1)+1)
        for i in (0, 1, n//2, n-1):
            w = tuple(j == i for j in range(n))
            self.assertEqual(q.decode(q.encode(w)), w)
        with self.assertRaises(ValueError):
            q.encode((False,)*n)
        old = sat_to_precoloring(CNF(3, ((1, 2, 3),))).target.graph
        self.assertEqual((old.nvertices, len(old.edges)), (14, 24))

    def test_reject(self):
        p = CNF(1, ((1,),))
        for target, mode in ((routes.RAW[0], 'exact'), (routes.NORMALIZED[0], 'strict_division'),
                             (routes.PRE, 'unknown'), ('sat', 'decision')):
            with self.assertRaises(ValueError):
                routes.build(p, target, contract=mode)
        with self.assertRaises(ValueError):
            routes.build(CNF(1, ((1, 1, 1, 1),)), source_id='3sat')
        r = routes.build(p, contract='strict_division')
        for tag in (-1, True, 3):
            with self.assertRaises(ValueError):
                r.encode_tagged((True,), tag)
        with self.assertRaises(ValueError):
            r.decode_tagged(())
        with self.assertRaises(ValueError):
            recover_count(r, 2)
