"""Independent block oracles, exact maps, closed counts and native transfer."""

from collections import Counter
from itertools import combinations, product
from math import comb
from unittest.mock import patch
import unittest

from np.graphs import Graph
from np.model import CNF
from np.families.partitions import (
    CliquePartition,
    complement,
    cardinality_polynomial,
    structured_count,
)
from np.families.coloring import Coloring, coloring_models
from np.encodings import partition_sizes
from np.encodings.partition_cnf import ENCODINGS
from np.transforms.partitions import (
    sat_to_clique_partition,
    normalized_coloring_to_partition,
    clique_partition_to_coloring,
    clique_partition_to_cnf,
    clique_partition_cnf_frontier,
)
from np.lab import models, count, oracle_models
from np.formulas import evaluate_formula, entry_for_reduction
from np.verify import audit_witnesses


def graphs(n):
    edges = tuple(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        yield Graph(n, tuple(e for j, e in enumerate(edges) if mask & (1 << j)), False)


def cnfs():
    for n in range(3):
        rows = tuple(
            tuple((i + 1) * value for i, value in enumerate(values) if value)
            for values in product((-1, 0, 1), repeat=n)
        )
        for mask in range(1 << len(rows)):
            yield CNF(n, tuple(row for j, row in enumerate(rows) if mask & (1 << j)))
    rows = tuple(product((1, -1), (2, -2), (3, -3)))
    for mask in range(256):
        yield CNF(3, tuple(row for j, row in enumerate(rows) if mask & (1 << j)))
    for width in range(5):
        for row in product((1, -1, 2, -2), repeat=width):
            yield CNF(2, (row,))


class PartitionTests(unittest.TestCase):
    def test_binary_value_precedence_arithmetic_and_unique_gate_extensions(self):
        from np.encodings.value_precedence import less_equal, increment, maximum
        from np.encodings.logic import Logic
        from np.encodings.recipe_sizes import Recipe
        from np.circuits import CircuitCNF

        for width in range(1, 5):
            c = CircuitCNF(2 * width)
            a = Recipe(2 * width)
            outputs = []
            for backend in (c, a):
                logic = Logic(backend)
                left = tuple(range(1, width + 1))
                right = tuple(range(width + 1, 2 * width + 1))
                outputs.append(
                    (
                        less_equal(logic, left, right),
                        increment(logic, left),
                        maximum(logic, left, right),
                    )
                )
            target = c.finish()
            self.assertEqual(a.parameters, target.parameters)
            le, inc, high = outputs[0]
            for x, y in product(range(1 << width), repeat=2):
                bits = tuple(bool(v & (1 << i)) for v in (x, y) for i in range(width))
                full = c.evaluate(bits)
                literal = lambda v: full[abs(v) - 1] == (v > 0)
                word = lambda w: sum(1 << i for i, v in enumerate(w) if literal(v))
                self.assertEqual(literal(le), x <= y)
                self.assertEqual(word(inc), x + 1)
                self.assertEqual(word(high), max(x, y))
                self.assertTrue(target.accepts(full))
            self.assertEqual(count(target), 1 << (2 * width))

    def audit(self, r, expected=None):
        result = audit_witnesses(
            r,
            oracle_models(r.source) if expected is None else expected,
            models(r.target),
        )
        e = entry_for_reduction(r)
        self.assertEqual(
            evaluate_formula(partition_sizes.spec(e), e, r.source), r.target.parameters
        )
        return result

    def test_all_graphs_through_five_every_signed_bound(self):
        cases = 0
        for n in range(6):
            for graph in graphs(n):
                for k in range(-1, n + 2):
                    p = CliquePartition(graph, k)
                    expected = set(oracle_models(p))
                    self.assertEqual(set(models(p)), expected)
                    self.assertEqual(count(p), len(expected))
                    cases += 1
        self.assertEqual(cases, 8705)

    def test_complete_cardinality_polynomials_and_structural_kernels(self):
        total = structured = 0
        for n in range(6):
            for graph in graphs(n):
                p = CliquePartition(graph, n)
                oracle = Counter(1 + max(w, default=-1) for w in oracle_models(p))
                poly = cardinality_polynomial(graph)
                self.assertEqual(
                    tuple(oracle[j] for j in range(n + 1)),
                    poly + (0,) * (n + 1 - len(poly)),
                )
                for k in range(n + 1):
                    fast = structured_count(graph, k)
                    if fast is not None:
                        self.assertEqual(
                            fast, sum(v for j, v in oracle.items() if j <= k)
                        )
                        structured += 1
                total += 1
        self.assertEqual(total, 1100)
        self.assertGreater(structured, 5000)
        c5 = Graph(5, tuple((v, (v + 1) % 5) for v in range(5)), False)
        self.assertIsNone(structured_count(c5, 3))

    def test_complement_bijections_all_small_graphs_and_color_bounds(self):
        total = 0
        for n in range(5):
            for graph in graphs(n):
                for k in range(-1, n + 2):
                    p = CliquePartition(graph, k)
                    self.audit(clique_partition_to_coloring(p))
                    if k >= 0:
                        q = Coloring(
                            complement(graph), k, kind="normalized-graph-coloring"
                        )
                        self.audit(normalized_coloring_to_partition(q))
                    total += 1
        self.assertEqual(total, 513)
        for graph in graphs(3):
            q = Coloring(graph, 3, kind="normalized-3-coloring")
            self.audit(normalized_coloring_to_partition(q, source_id=q.kind))

    def test_sat_palette_bijections_all_small_and_all_eight_clause_subsets(self):
        total = 0
        for p in cnfs():
            expected = tuple(oracle_models(p))
            for mode in ("palette", "matching"):
                self.audit(sat_to_clique_partition(p, free_encoding=mode), expected)
                if p.is_3cnf:
                    self.audit(
                        sat_to_clique_partition(
                            p, source_id="3sat", free_encoding=mode
                        ),
                        expected,
                    )
            total += 1
        self.assertEqual(total, 1119)

    def test_complete_two_block_inputs_use_a_clause_free_binary_word(self):
        for n in range(2, 7):
            p = CliquePartition(Graph(n, tuple(combinations(range(n), 2)), False), 2)
            for narrow in (False, True):
                r = clique_partition_to_cnf(p, domain_encoding="binary", width_three=narrow)
                self.assertEqual(r.target, CNF(n - 1, ()))
                self.assertEqual(count(r.target), 2 ** (n - 1))
                self.audit(r)

    def test_free_matching_tradeoff_normalization_and_dense_binary_scenario(self):
        from np.encodings.partition_cnf import plan
        from np.encodings.recipe_sizes import Recipe

        for n in (0, 1, 2, 3, 10, 100):
            p = CNF(n, ())
            r = sat_to_clique_partition(p, free_encoding="matching")
            self.assertEqual(
                (
                    r.target.graph.nvertices,
                    len(r.target.graph.edges),
                    r.target.threshold,
                ),
                (2 * n, n, 2 * n),
            )
            self.assertEqual(count(r.target), 1 << n)
            for bits in ((False,) * n, (True,) * n):
                self.assertEqual(r.decode(r.encode(bits)), bits)
        normalized = sat_to_clique_partition(CNF(2, ((1, 1, 1, 1), (1,), (2, -2))))
        simple = sat_to_clique_partition(CNF(2, ((1,),)))
        self.assertEqual(normalized.target, simple.target)
        false = sat_to_clique_partition(CNF(100, ((),))).target
        self.assertEqual((false.graph.nvertices, false.threshold), (0, -1))
        p = CliquePartition(Graph(64, tuple(combinations(range(64), 2)), False), 64)
        costs = {}
        for mode in ENCODINGS:
            c, _, _ = plan(p, Recipe, domain_encoding=mode, width_three=True)
            costs[mode] = c.parameters
        self.assertLess(costs["binary"]["L"], costs["compact"]["L"])
        r = clique_partition_to_cnf(p, domain_encoding="binary", width_three=True)
        for w in ((0,) * 64, tuple(range(64)), tuple(min(i, 5) for i in range(64))):
            target = r.encode(w)
            self.assertTrue(r.target.accepts(target))
            self.assertEqual(r.decode(target), w)

    def test_all_tiny_cnf_modes_both_widths_and_independent_target_truths(self):
        total = independent = 0
        for n in range(5):
            for graph in graphs(n):
                for k in range(-1, n + 2):
                    p = CliquePartition(graph, k)
                    expected = tuple(oracle_models(p))
                    for mode, three in product(ENCODINGS, (False, True)):
                        r = clique_partition_to_cnf(
                            p, domain_encoding=mode, width_three=three
                        )
                        self.audit(r, expected)
                        if r.target.nvars <= 12:
                            self.assertEqual(
                                set(oracle_models(r.target)), set(models(r.target))
                            )
                            independent += 1
                        total += 1
        self.assertEqual(total, 3078)
        self.assertGreater(independent, 1000)

    def test_direct_closed_forms_and_growing_domain_shapes(self):
        total = 0
        for n in range(2, 6):
            for graph in graphs(n):
                if not graph.edges:
                    continue
                for k in range(2, n + 1):
                    p = CliquePartition(graph, k)
                    r = clique_partition_to_cnf(p)
                    ds = tuple(min(i + 1, k) for i in range(n))
                    I = sum(ds)
                    D = sum(comb(d, 2) for d in ds)
                    P = sum(i - a + 2 for i, d in enumerate(ds) for a in range(1, d))
                    es = set(graph.edges)
                    F = sum(
                        ds[i] for i, j in combinations(range(n), 2) if (i, j) not in es
                    )
                    q = r.target.parameters
                    self.assertEqual(
                        (q["n"], q["m"], q["L"]), (I, I + D + F, I + 2 * D + P + 2 * F)
                    )
                    total += 1
        self.assertGreater(total, 4000)

    def test_large_cluster_chordal_and_huge_bounds_without_enumeration(self):
        graph = Graph(100, tuple((2 * i, 2 * i + 1) for i in range(50)), False)
        with patch(
            "np.families.partitions.models", side_effect=AssertionError("enumeration")
        ):
            self.assertEqual(count(CliquePartition(graph, 100)), 1 << 50)
            self.assertEqual(
                count(CliquePartition(graph, 75)), sum(comb(50, j) for j in range(26))
            )
        complete = Graph(100, tuple(combinations(range(100), 2)), False)
        self.assertEqual(count(CliquePartition(complete, 2)), 1 << 99)
        bell = [1]
        for n in range(100):
            bell.append(sum(comb(n, j) * bell[j] for j in range(n + 1)))
        self.assertEqual(count(CliquePartition(complete, 1 << 127)), bell[100])
        with patch(
            "np.families.coloring.coloring_models",
            side_effect=AssertionError("color enumeration"),
        ):
            self.assertEqual(
                count(
                    Coloring(complement(graph), 100, kind="normalized-graph-coloring")
                ),
                1 << 50,
            )
            p = sat_to_clique_partition(CNF(100, ())).target
            self.assertEqual(count(p), 1 << 100)
            self.assertEqual(
                count(Coloring(complement(p.graph), 3, kind="normalized-3-coloring")),
                1 << 100,
            )
        with self.assertRaises(ValueError):
            oracle_models(CliquePartition(complete, 100))

    def test_raw_label_and_edge_cover_counts_are_separate_relations(self):
        graph = Graph(3, tuple(combinations(range(3), 2)), False)
        p = CliquePartition(graph, 3)
        q = Coloring(complement(graph), 3)
        self.assertEqual((count(p), count(q)), (5, 27))
        fibers = Counter()
        for w in coloring_models(q):
            order = {}
            key = tuple(order.setdefault(x, len(order)) for x in w)
            fibers[key] += 1
        self.assertEqual(sorted(fibers.values()), [3, 6, 6, 6, 6])
        cliques = tuple(frozenset(e) for e in graph.edges) + (frozenset(range(3)),)
        covers = sum(
            all(any(set(e) <= c for c in chosen) for e in graph.edges)
            for j in range(4)
            for chosen in combinations(cliques, j)
        )
        self.assertEqual(covers, 8)

    def test_relabeling_and_canonical_block_vectors(self):
        for graph in graphs(4):
            p = CliquePartition(graph, 3)
            permutation = (2, 0, 3, 1)
            g = Graph(
                4,
                tuple((permutation[a], permutation[b]) for a, b in graph.edges),
                False,
            )
            q = CliquePartition(g, 3)
            mapped = set()
            for w in models(p):
                row = [0] * 4
                for i, c in enumerate(w):
                    row[permutation[i]] = c
                order = {}
                mapped.add(tuple(order.setdefault(x, len(order)) for x in row))
            self.assertEqual(mapped, set(models(q)))

    def test_frontier_deduplication_widths_and_invalid_options(self):
        for graph in (
            Graph(6, tuple(combinations(range(6), 2)), False),
            Graph(5, ((0, 1), (1, 2), (2, 3), (3, 4), (0, 4)), False),
        ):
            p = CliquePartition(graph, 3)
            for three in (False, True):
                rs = clique_partition_cnf_frontier(p, width_three=three)
                self.assertTrue(rs)
                costs = [
                    tuple(r.target.parameters[k] for k in ("n", "m", "L", "k"))
                    for r in rs
                ]
                for r, cost in zip(rs, costs):
                    self.audit(r)
                    self.assertFalse(
                        any(
                            other != cost and all(a <= b for a, b in zip(other, cost))
                            for other in costs
                        )
                    )
        with self.assertRaises(ValueError):
            clique_partition_to_cnf(p, domain_encoding="bad")

    def test_validation_empty_signed_boundaries_and_source_independence(self):
        for graph, k in (
            (None, 1),
            (Graph(1, (), True), 1),
            (Graph(0, (), False), True),
        ):
            with self.assertRaises(ValueError):
                CliquePartition(graph, k)
        p = CliquePartition(Graph(3, tuple(combinations(range(3), 2)), False), 3)
        for w in ((), (False, 0, 0), (1, 1, 1), (0, 2, 2), (0, -1, 0), [0, 0, 0]):
            self.assertFalse(p.accepts(w))
        for k in (-(1 << 127), 0, 1, 1 << 127):
            p = CliquePartition(p.graph, k)
            self.audit(clique_partition_to_cnf(p))
            self.audit(clique_partition_to_coloring(p))
        with (
            patch("np.lab.solve", side_effect=AssertionError("solver")),
            patch("np.lab.count", side_effect=AssertionError("counter")),
            patch(
                "np.transforms.coloring.sat_to_coloring",
                side_effect=AssertionError("public chain"),
            ),
        ):
            r = sat_to_clique_partition(CNF(2, ((1, -2),)))
            clique_partition_to_cnf(r.target)
        with self.assertRaises(ValueError):
            normalized_coloring_to_partition(Coloring(Graph(1, (), False), 3))


if __name__ == "__main__":
    unittest.main()
