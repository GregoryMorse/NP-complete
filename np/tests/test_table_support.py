"""Independent local pruning schedules and global projection checks."""

from collections import Counter
from itertools import product
import unittest

from np.families.color_lists import ListColoring3, Precoloring3
from np.families.csp import FiniteCSP
from np.families.graph_maps import GraphMapping, KINDS
from np.graphs import Graph
from np.lab import oracle_models
from np.research.finite_tables.support import routes
from np.tests.test_clause_tables import inventory
from np.tests.test_layered_maps import examples, sources

BIT = (0, 1)
PAIRS = tuple(product(BIT, repeat=2))
EQ = ((0, 0), (1, 1))
NE = ((0, 1), (1, 0))
ALL = tuple(tuple(a for i, a in enumerate(PAIRS) if mask >> i & 1) for mask in range(16))


def profiles():
    yield from examples()
    yield FiniteCSP((BIT,)*3, (((0, 1), PAIRS), ((1, 0), EQ), ((1, 2), NE)))
    yield FiniteCSP((BIT,)*2, (((0, 1), NE), ((1, 0), EQ)))
    yield FiniteCSP((BIT,)*4, (((0, 1), EQ), ((2, 3), ())))
    yield FiniteCSP((BIT,)*2, (((), ()), ((1, 0), NE)))
    yield FiniteCSP((BIT,)*3, (((0, 1), EQ), ((1, 2), EQ), ((2, 0), NE)))
    yield FiniteCSP((BIT,)*3, (((0, 1), EQ), ((1, 2), EQ), ((2, 0), PAIRS[:3])))
    yield FiniteCSP((BIT,)*5, (((4, 2, 0), ((0, 1, 1), (0, 0, 1), (1, 0, 0))),
                                ((2, 4, 3), ((1, 0, 1), (0, 1, 1))), ((0, 1), EQ)))
    yield FiniteCSP(((0, 2**80), (4, 9), ()), (((0, 1), ((0, 4), (2**80, 9))),))
    yield FiniteCSP(((1, 2, 3), (1, 3), (1, 2)), (((2, 0), ((1, 3), (2, 3))),
                                               ((1, 0), ((1, 1), (1, 3), (3, 2)))))
    for mask in range(16):
        yield FiniteCSP((BIT,)*4, (((0, 1), EQ), ((0, 2), ALL[mask]), ((1, 3), NE)), 'binary-csp')
    for mask in range(16):
        yield FiniteCSP((BIT,)*3, (((0, 2, 1), tuple((a, b, a ^ b) for a, b in PAIRS)),
                                    ((2, 0), ALL[mask]), ((1,), ((0,),))))


def nontrivial():
    path = Graph(3, ((0, 1), (1, 2)), False)
    yield 'list-3-coloring', ListColoring3(path, ((0,), BIT, (0, 1, 2)))
    yield 'precoloring-extension-3', Precoloring3(path, ((0, 1), (2, 2)))
    for kind in KINDS:
        yield kind, GraphMapping(path, path, kind)
        yield kind, GraphMapping(Graph(2, ((0, 1),)), Graph(4, ((0, 1), (2, 3), (3, 2))), kind)
    yield 'binary-csp', FiniteCSP((BIT,)*3, (((0, 1), EQ), ((1, 2), NE)), 'binary-csp')
    yield 'finite-csp', FiniteCSP((BIT,)*4, (((1, 0, 3), ((0, 0, 1), (1, 1, 0))),
                                              ((0, 2), NE)))


def slow(p, reverse):
    """Delete one tuple at a time by comparing dictionaries on all common variables."""
    live = [list(rows) for _, rows in p.tables]
    order = range(len(live))
    if reverse:
        order = order[::-1]

    def unsupported():
        for i in order:
            scope = p.tables[i][0]
            for x in live[i]:
                left = dict(zip(scope, x, strict=True))
                for j in order:
                    other = p.tables[j][0]
                    if not any(all(v not in left or left[v] == a for v, a in zip(other, y))
                               for y in live[j]):
                        return i, x
        return None

    while bad := unsupported():
        i, x = bad
        live[i].remove(x)
    return tuple(map(tuple, live))


def project(w, scope):
    return tuple(w[v] for v in scope)


def forest_census():
    """All Boolean edge predicates on a three-edge path and star."""
    stats = Counter()
    for scopes in (((0, 1), (2, 1), (2, 3)), ((1, 0), (0, 2), (3, 0))):
        for relations in product(ALL, repeat=3):
            p = FiniteCSP((BIT,)*4, tuple(zip(scopes, relations)), 'binary-csp')
            xs = sources(p)
            a = routes.plan(p)
            stats['forests'] += 1
            if not xs:
                assert a.live == ((),)*3
                stats['negative'] += 1
                continue
            assert all(set(d) == {x[v] for x in xs} for v, d in enumerate(a.domains))
            for i, scope in enumerate(scopes):
                assert set(a.live[i]) == {project(x, scope) for x in xs}
                missing = set(product(*(a.domains[v] for v in scope)))-set(relations[i])
                assert bool(missing) == (i in a.retained)
                if missing:
                    # An equivalent representation using only these scopes must
                    # reject this word on its own edge. All other projections extend.
                    for w in product(*a.domains):
                        if project(w, scope) in missing and all(
                            i == j or project(w, t) in a.live[j] for j, t in enumerate(scopes)
                        ):
                            missing.discard(project(w, scope))
                            stats['splices'] += 1
                    assert not missing
            stats['positive'] += 1
    return dict(stats)


class TableSupportTests(unittest.TestCase):
    def test_schedules_and_ordinary_assignments(self):
        for p in profiles():
            a = routes.plan(p)
            self.assertEqual(a.live, slow(p, False))
            self.assertEqual(a.live, slow(p, True))
            xs = sources(p)
            for mode in routes.CONTRACTS:
                r = routes.build(p, contract=mode)
                actual = inventory(r, xs, mode == 'strict_division')
                self.assertEqual(actual, set(sources(r.target)))
                self.assertEqual(routes.vector(r.target), a.dimensions(p, mode == 'strict_division'))
                self.assertEqual(r.target.kind, p.kind)
                self.assertEqual(routes.build(r.target).target, r.target)

    def test_full_table_with_derived_holes(self):
        p = FiniteCSP((BIT,)*2, (((1, 0), PAIRS), ((0, 1), EQ)))
        self.assertEqual(routes.closure(p), (EQ, EQ))
        self.assertEqual(routes.plan(p).retained, (1,))
        self.assertEqual(routes.build(p).target.tables, (((0, 1), EQ),))

    def test_multiport_overlap(self):
        # Both predicates support every individual value but disagree on the pair.
        p = FiniteCSP((BIT,)*4, (((2, 0, 1), tuple((a, b, b) for a, b in PAIRS)),
                                 ((1, 3, 0), tuple((a, b, 1-a) for a, b in PAIRS))))
        self.assertTrue(all({x[k] for x in rows} == set(BIT) for _, rows in p.tables for k in range(3)))
        q = routes.build(p).target
        self.assertEqual(q.domains, ((),)*4)
        self.assertEqual(q.tables, ())
        self.assertEqual(sources(q), [])

    def test_cycles_limit(self):
        for last, accepted in ((NE, []), (PAIRS[:3], [(0, 0, 0)])):
            p = FiniteCSP((BIT,)*3, (((0, 1), EQ), ((1, 2), EQ), ((2, 0), last)))
            self.assertEqual(routes.plan(p).domains, p.domains)
            self.assertEqual(sources(routes.build(p).target), accepted)

    def test_forest_projection(self):
        self.assertEqual(forest_census()['forests'], 8192)

    def test_nontrivial_routes(self):
        from np.registry import registry
        from np.routing import route_registry
        roster = [*routes.consumers(registry(), route_registry()), *routes.identities(registry())]
        for src, p in nontrivial():
            xs = set(oracle_models(p))
            self.assertTrue(xs)
            for row in (r for r in roster if r['source'] == src):
                for mode in routes.CONTRACTS:
                    r = routes.route(row, p, contract=mode)
                    self.assertEqual(r.target.kind, row['target'])
                    inventory(r, xs, mode == 'strict_division')

    def test_invalid_assignments(self):
        p = FiniteCSP((BIT,), (((0,), ((1,),)),))
        r = routes.build(p, contract='strict_division')
        for tag in (-1, 2, True):
            with self.assertRaises(ValueError):
                r.encode_tagged((1,), tag)
        with self.assertRaises(ValueError):
            r.encode((0,))
        with self.assertRaises(ValueError):
            r.decode((1, 2))
        with self.assertRaises(ValueError):
            routes.build(p, contract='bad')
