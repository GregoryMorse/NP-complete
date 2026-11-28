"""Independent graph predicates, complete small counts, and native transfers."""

from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from random import Random
import unittest

from np.graphs import Graph
from np.classic import VertexSubset
from np.families.deletions import GraphDeletion, KINDS
from np.families.deletion_views import cover_view
from np.families.independent_sets import BoundedCounter, cardinality_polynomial
from np.transforms.deletions import cover_to_directed_deletion
from np.lab import models, count, oracle_models, solve
from np.verify import audit_witnesses


def graphs(n, directed):
    possible = tuple(
        (a, b) for a in range(n) for b in range(n) if a != b and (directed or a < b)
    )
    for mask in range(1 << len(possible)):
        yield Graph(
            n,
            tuple(edge for j, edge in enumerate(possible) if mask & (1 << j)),
            directed,
        )


@lru_cache(20000)
def reference_graph(g, kind):
    n = g.nvertices
    if g.directed:
        return any(
            all(order.index(a) < order.index(b) for a, b in g.edges)
            for order in permutations(range(n))
        )
    if kind == "odd-cycle-transversal":
        return any(
            all(colors[a] != colors[b] for a, b in g.edges)
            for colors in product((0, 1), repeat=n)
        )
    remaining = set(range(n))
    components = 0
    while remaining:
        components += 1
        seen = {remaining.pop()}
        todo = list(seen)
        while todo:
            a = todo.pop()
            for u, v in g.edges:
                b = v if u == a else u if v == a else None
                if b in remaining:
                    remaining.remove(b)
                    seen.add(b)
                    todo.append(b)
    return len(g.edges) == n - components


def independent_vectors(p):
    for w in product((False, True), repeat=p.slots):
        edges = tuple(
            (a, b)
            for j, (a, b) in enumerate(p.graph.edges)
            if not (w[j] if p.arcs else w[a] or w[b])
        )
        if reference_graph(Graph(p.graph.nvertices, edges, p.graph.directed), p.kind):
            yield w


def fan(g, k):
    n = g.nvertices
    edges = list(g.edges)
    for a, b in g.edges:
        for _ in range(k + 1):
            edges.extend(((a, n), (b, n)))
            n += 1
    return Graph(n, tuple(edges), False)


def ports(g, k):
    n = 2 * g.nvertices
    edges = [(2 * v, 2 * v + 1) for v in range(g.nvertices)]
    for a, b in g.edges:
        for x, y in ((a, b), (b, a)):
            for _ in range(k + 1):
                edges.extend(((2 * x + 1, n), (n, 2 * y)))
                n += 1
    return Graph(n, tuple(edges), True)


class DeletionNativeTests(unittest.TestCase):
    def test_all_undirected_graphs_through_five_vertices_every_bound(self):
        cases = 0
        for kind in ("feedback-vertex-set", "odd-cycle-transversal"):
            for n in range(6):
                for g in graphs(n, False):
                    p = GraphDeletion(g, n, kind)
                    expected = set(independent_vectors(p))
                    self.assertEqual(set(oracle_models(p)), expected)
                    self.assertEqual(set(models(p)), expected)
                    for k in range(-1, n + 2):
                        q = GraphDeletion(g, k, kind)
                        wanted = {w for w in expected if sum(w) <= k}
                        self.assertEqual(count(q), len(wanted), q)
                        if k in (0, 1, n // 2):
                            self.assertEqual(set(models(q)), wanted, q)
                        cases += 1
        self.assertEqual(cases, 17410)

    def test_all_directed_vertex_deletions_through_four_vertices(self):
        cases = 0
        for n in range(5):
            for g in graphs(n, True):
                p = GraphDeletion(g, n, "directed-feedback-vertex-set")
                expected = set(independent_vectors(p))
                self.assertEqual(set(oracle_models(p)), expected)
                self.assertEqual(set(models(p)), expected)
                for k in range(-1, n + 2):
                    q = GraphDeletion(g, k, p.kind)
                    wanted = {w for w in expected if sum(w) <= k}
                    self.assertEqual(count(q), len(wanted), q)
                    if k == 1:
                        self.assertEqual(set(models(q)), wanted, q)
                    cases += 1
        self.assertEqual(cases, 29083)

    def test_all_directed_arc_deletions_through_four_vertices(self):
        cases = candidates = 0
        for n in range(5):
            for g in graphs(n, True):
                p = GraphDeletion(g, len(g.edges), "directed-feedback-arc-set")
                expected = set(independent_vectors(p))
                candidates += 1 << p.slots
                self.assertEqual(set(oracle_models(p)), expected)
                self.assertEqual(set(models(p)), expected)
                histogram = [0] * (p.slots + 1)
                for w in expected:
                    histogram[sum(w)] += 1
                for k in range(-1, p.slots + 2):
                    q = GraphDeletion(g, k, p.kind)
                    self.assertEqual(count(q), sum(histogram[: max(0, k + 1)]), q)
                    if k == p.slots // 2:
                        self.assertEqual(
                            set(models(q)), {w for w in expected if sum(w) <= k}
                        )
                    cases += 1
        self.assertEqual((cases, candidates), (37270, 532181))

    def test_raw_vertex_cover_bijection_all_small_graphs_and_bounds(self):
        total = 0
        for n in range(5):
            for g in graphs(n, False):
                for k in range(-1, n + 2):
                    p = VertexSubset(g, k, "vertex-cover")
                    r = cover_to_directed_deletion(p)
                    audit_witnesses(r, oracle_models(p), models(r.target))
                    self.assertEqual(count(p), count(r.target))
                    total += 1
        self.assertEqual(total, 513)

    def test_fan_views_keep_all_slack_multiplicities_and_relabel(self):
        rng = Random(47)
        for n in range(5):
            for g in graphs(n, False):
                for k in range(min(n, 3) + 1):
                    target = fan(g, k)
                    free = (k + 1) * len(g.edges)
                    covers = tuple(oracle_models(VertexSubset(g, k, "vertex-cover")))
                    expected = sum(
                        sum(comb(free, j) for j in range(min(free, k - sum(w)) + 1))
                        for w in covers
                    )
                    for kind in ("feedback-vertex-set", "odd-cycle-transversal"):
                        p = GraphDeletion(target, k, kind)
                        self.assertEqual(count(p), expected)
                        self.assertEqual(len(tuple(oracle_models(p))), expected)
                        self.assertEqual(set(models(p)), set(oracle_models(p)))
                        if k and g.edges:
                            self.assertIsNotNone(cover_view(p))
                    if k == 1 and g.edges:
                        rename = rng.sample(range(target.nvertices), target.nvertices)
                        other = Graph(
                            target.nvertices,
                            tuple((rename[a], rename[b]) for a, b in target.edges),
                            False,
                        )
                        self.assertEqual(count(GraphDeletion(other, k)), expected)
                        perturbed = Graph(other.nvertices, other.edges[:-1], False)
                        p = GraphDeletion(perturbed, k)
                        self.assertEqual(count(p), len(tuple(oracle_models(p))))

    def test_port_views_keep_slack_counts_and_reject_perturbed_shapes(self):
        rng = Random(48)
        for n in range(4):
            for g in graphs(n, False):
                for k in range(min(n, 3) + 1):
                    target = ports(g, k)
                    free = 4 * (k + 1) * len(g.edges)
                    expected = sum(
                        sum(comb(free, j) for j in range(min(free, k - sum(w)) + 1))
                        for w in oracle_models(VertexSubset(g, k, "vertex-cover"))
                    )
                    p = GraphDeletion(target, k, "directed-feedback-arc-set")
                    self.assertEqual(count(p), expected)
                    self.assertEqual(set(models(p)), set(oracle_models(p)))
                    if k and g.edges:
                        self.assertIsNotNone(cover_view(p))
                    if k == 1 and g.edges:
                        rename = rng.sample(range(target.nvertices), target.nvertices)
                        other = Graph(
                            target.nvertices,
                            tuple((rename[a], rename[b]) for a, b in target.edges),
                            True,
                        )
                        self.assertEqual(
                            count(GraphDeletion(other, k, p.kind)), expected
                        )
                        other = Graph(other.nvertices, other.edges[:-1], True)
                        q = GraphDeletion(other, k, p.kind)
                        self.assertEqual(count(q), len(tuple(oracle_models(q))))

    def test_compact_bundle_views_require_a_tight_clique_bound(self):
        from np.research.graph_deletion.tight_cover import from_cover

        triangle = Graph(3, ((0, 1), (0, 2), (1, 2)), False)
        for kind in ('feedback-vertex-set', 'odd-cycle-transversal', 'directed-feedback-arc-set'):
            p = from_cover(triangle, 2, kind).target
            n = p.graph.nvertices
            relabeled_edges = tuple((n - 1 - a, n - 1 - b) for a, b in p.graph.edges)
            relabeled = Graph(n, relabeled_edges, p.graph.directed)
            for graph in (p.graph, relabeled):
                tight = GraphDeletion(graph, 2, kind)
                self.assertIsNotNone(cover_view(tight))
                self.assertEqual(count(tight), 3)
                self.assertEqual(set(models(tight)), set(oracle_models(tight)))
                slack = GraphDeletion(graph, 3, kind)
                self.assertIsNone(cover_view(slack))
                self.assertGreater(count(slack), 3)
                self.assertEqual(set(models(slack)), set(oracle_models(slack)))

    def test_components_cardinality_bounds_and_large_free_choices(self):
        for kind in KINDS:
            directed = kind.startswith("directed-")
            g = Graph(100, (), directed)
            if kind == "directed-feedback-arc-set":
                g = Graph(101, tuple((v, v + 1) for v in range(100)), True)
            p = GraphDeletion(g, 100, kind)
            self.assertEqual(count(p), 1 << 100)
            self.assertEqual(
                count(GraphDeletion(g, 50, kind)), sum(comb(100, j) for j in range(51))
            )
        g = Graph(106, ((0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)), False)
        expected = sum(comb(100, j) for j in range(2)) * 9
        # At budget three: one deletion per triangle, plus one optional free
        # vertex, or a second deletion in exactly one of the triangles.
        expected += 18
        for kind in ("feedback-vertex-set", "odd-cycle-transversal"):
            self.assertEqual(count(GraphDeletion(g, 3, kind)), expected)
        dag = Graph(100, tuple((i, i + 1) for i in range(99)), True)
        self.assertEqual(
            count(GraphDeletion(dag, 1 << 127, "directed-feedback-vertex-set")),
            1 << 100,
        )
        with self.assertRaises(ValueError):
            tuple(oracle_models(GraphDeletion(Graph(21, (), False), 10)))

    def test_bounded_independent_counter_matches_all_small_cardinality_polynomials(
        self,
    ):
        for n in range(6):
            for g in graphs(n, False):
                adj = tuple(sum(1 << v for v in row) for row in g.adjacency)
                polynomial = cardinality_polynomial(adj)
                counter = BoundedCounter(adj)
                for need in range(-1, n + 2):
                    self.assertEqual(
                        counter.count(need), sum(polynomial[max(0, need) :])
                    )

    def test_validation_direction_flags_and_full_boolean_witnesses(self):
        invalid = [
            lambda: GraphDeletion(Graph(0, ()), 0),
            lambda: GraphDeletion(Graph(0, (), False), 0, "directed-feedback-arc-set"),
            lambda: GraphDeletion(Graph(0, (), False), True),
            lambda: GraphDeletion(Graph(0, (), False), 0, "unknown"),
            lambda: GraphDeletion(None, 0),
        ]
        for f in invalid:
            with self.assertRaises(ValueError):
                f()
        for kind in KINDS:
            p = GraphDeletion(
                Graph(2, ((0, 1),), kind.startswith("directed-")), 2, kind
            )
            self.assertFalse(p.accepts((1,) * p.slots))
            self.assertFalse(p.accepts([False] * p.slots))
            self.assertFalse(p.accepts((False,) * (p.slots + 1)))
            self.assertIsNotNone(solve(p))


if __name__ == "__main__":
    unittest.main()
