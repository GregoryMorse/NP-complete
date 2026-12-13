"""Independent inventories and layout minima for the directed CSP path."""

from itertools import combinations, product
import unittest

from np.families.csp import FiniteCSP
from np.families.graph_maps import KINDS, count, models
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.layered_maps import routes
from np.transforms.graph_maps import csp_to_compact_map, csp_to_typed_map


def examples():
    # Exhaust every binary relation on pairs of domains of sizes 0, 1 or 2.
    for a, b in product(range(3), repeat=2):
        domains = ((1, 4)[:a], (0, 3)[:b])
        rows = list(product(*domains))
        for mask in range(1 << len(rows)):
            table = tuple(row for i, row in enumerate(rows) if mask >> i & 1)
            yield FiniteCSP(domains, (((0, 1), table),), 'binary-csp')
    yield FiniteCSP((), ())
    yield FiniteCSP((), (((), ((),)),))
    yield FiniteCSP((), (((), ()),))
    yield FiniteCSP(((2, 9),), ())
    yield FiniteCSP(((1, 4),), (((0,), ((1,),)), ((0,), ((4,),))))
    yield FiniteCSP(((0, 3), (2, 7)), (((1, 1), ((2, 2), (7, 2))),))
    bits = ((0, 1),)*3
    yield FiniteCSP(bits, (((2, 0, 1), ((0, 1, 1), (1, 0, 0))),))
    yield FiniteCSP(bits, (((2, 0), ((0, 0), (1, 1))), ((1, 0), ((0, 1), (1, 0)))))
    yield FiniteCSP(bits, (((0,), ((0,),)), ((0,), ((1,),))))
    yield FiniteCSP(((0, 1), (0,), tuple(range(5))), ())


def sources(p):
    return [w for w in product(*p.domains) if p.accepts(w)]


def variants(p):
    yield 'decision', None
    yield 'exact', None
    for i in range(len(routes.plan(p).sizes)) or (None,):
        yield 'strict_division', i


def census():
    """Enumerate all forward arc sets and rank assignments up to four layers."""
    patterns = rigid = 0
    for s in range(5):
        possible = list(combinations(range(s), 2))
        for mask in range(1 << len(possible)):
            edges = {e for i, e in enumerate(possible) if mask >> i & 1}
            maps = sum(all(f[a] < f[b] for a, b in edges) for f in product(range(s), repeat=s))
            path = all((i, i+1) in edges for i in range(s-1))
            if (maps == 1) != path:
                raise AssertionError((s, edges, maps))
            patterns += 1
            rigid += path
    return dict(patterns=patterns, rigid=rigid)


class LayeredTests(unittest.TestCase):
    def test_inventories(self):
        for p in examples():
            xs = sources(p)
            for mode in KINDS:
                for contract, layer in variants(p):
                    r = routes.build(p, mode, contract=contract, layer=layer)
                    q = r.target
                    d = count_factor(r)
                    self.assertEqual(d, 1+int(contract == 'strict_division'))
                    self.assertEqual(r.predicted_size, q.size)
                    actual = set(models(q))
                    if q.host.nvertices**q.pattern.nvertices <= 5000:
                        all_maps = product(range(q.host.nvertices), repeat=q.pattern.nvertices)
                        self.assertEqual(actual, {y for y in all_maps if q.accepts(y)})
                    self.assertEqual(len(actual), count(q))
                    self.assertEqual(len(actual), d*len(xs))
                    self.assertEqual(recover_count(r, len(actual)), len(xs))
                    pairs = set(product(xs, range(d)))
                    self.assertEqual({encode_with_tag(r, x, j) for x, j in pairs}, actual)
                    self.assertEqual({decode_with_tag(r, y) for y in actual}, pairs)
                    for x, j in pairs:
                        self.assertEqual(decode_with_tag(r, encode_with_tag(r, x, j)), (x, j))

    def test_chain_and_frontier(self):
        self.assertEqual(census(), dict(patterns=76, rigid=13))
        for p in examples():
            spec = routes.plan(p)
            points = [routes.vector(routes.build(p, contract='strict_division', layer=k).target)
                      for k in range(len(spec.sizes))]
            if points:
                indices = {i for i, x in enumerate(points)
                           if not any(z != x and all(u <= v for u, v in zip(z, x)) for z in points)}
                self.assertEqual(set(spec.frontier()), indices)
                self.assertEqual(routes.vector(routes.build(p, contract='strict_division').target), min(points))
        # One internal singleton touches two products, the larger end touches just one.
        self.assertEqual(routes.plan(list(examples())[-1]).frontier(), (1, 0))
        ties = FiniteCSP(((1, 2), (2, 3)), ())
        self.assertEqual(routes.plan(ties).frontier(), (0, 1))

    def test_competing_formats(self):
        for p in examples():
            path = routes.vector(routes.build(p).target)
            compact = csp_to_compact_map(p, source_id=p.kind)
            self.assertTrue(all(u <= v for u, v in zip(path, routes.vector(compact.target))))
        equality = FiniteCSP(((0, 1),)*2, (((0, 1), ((0, 0), (1, 1))),))
        new = routes.build(equality)
        old = csp_to_compact_map(equality)
        self.assertEqual(routes.vector(new.target), (3, 3, 6, 8))
        self.assertEqual((count(new.target), count(old.target)), (2, 12))
        self.assertEqual(recover_count(old, 12), 2)
        wide = FiniteCSP((tuple(range(10)),)*2, ())
        a = routes.vector(routes.build(wide).target)
        b = routes.vector(csp_to_typed_map(wide).target)
        self.assertLess(a[2], b[2])
        self.assertGreater(a[3], b[3])

    def test_invalid_inputs(self):
        p = FiniteCSP(((0, 1),), ())
        for options in (dict(contract='bad'), dict(target_id='sat'), dict(layer=0),
                        *(dict(contract='strict_division', layer=k) for k in (False, -1, 1))):
            with self.assertRaises(ValueError):
                routes.build(p, **options)
        with self.assertRaises(ValueError):
            routes.build(None)
        r = routes.build(p, contract='strict_division')
        for x, j in [((0,), 2), ((0,), True), ((3,), 0)]:
            with self.assertRaises(ValueError):
                r.encode_tagged(x, j)
        with self.assertRaises(ValueError):
            r.decode_tagged((4,))
        with self.assertRaises(ValueError):
            recover_count(r, 1)
