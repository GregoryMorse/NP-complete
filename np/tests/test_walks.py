"""Canonical variable-length witnesses, independent permutations and fibers."""

from itertools import combinations, product
from math import comb, factorial
from unittest.mock import patch
import unittest

from np.graphs import Graph
from np.rubin import HamiltonianPath
from np.families.walks import LongestWalk, KINDS
from np.transforms.walks import (
    hamiltonian_to_longest_walk,
    longest_walk_to_cnf,
    longest_walk_cnf_frontier,
)
from np.encodings.walk_cnf import plan
from np.encodings import walk_sizes
from np.circuits import CircuitCNF
from np.lab import count, models, oracle_models
from np.formulas import entry_for_reduction, evaluate_formula
from np.verify import audit_witnesses
from np.tests.test_partitions import graphs


class LongestWalkTests(unittest.TestCase):
    def audit(self, r, expected=None):
        result = audit_witnesses(
            r,
            oracle_models(r.source) if expected is None else expected,
            models(r.target),
        )
        e = entry_for_reduction(r)
        self.assertEqual(
            evaluate_formula(walk_sizes.spec(e), e, r.source), r.target.parameters
        )
        return result

    def test_all_small_graphs_native_paths_cycles_and_every_bound(self):
        cases = 0
        for n in range(6):
            for graph in graphs(n):
                for kind in KINDS:
                    all_expected = tuple(oracle_models(LongestWalk(graph, 0, kind)))
                    for k in range(-1, n + 2):
                        p = LongestWalk(graph, k, kind)
                        expected = {w for w in all_expected if len(w) >= p.minimum}
                        self.assertEqual(set(models(p)), expected)
                        self.assertEqual(count(p), len(expected))
                        cases += 1
        self.assertEqual(cases, 17410)

    def test_spanning_bridges_and_empty_hamiltonian_path_all_small_graphs(self):
        total = 0
        for n in range(6):
            for graph in graphs(n):
                for cyclic in (False, True):
                    source = graph if cyclic else HamiltonianPath(graph)
                    r = hamiltonian_to_longest_walk(source, cyclic=cyclic)
                    result = self.audit(r)
                    self.assertEqual(count(r.target), result.source_count)
                    total += 1
        self.assertEqual(total, 2200)
        r = hamiltonian_to_longest_walk(HamiltonianPath(Graph(0, (), False)))
        self.assertEqual((r.encode(()), r.decode((0,))), ((0,), ()))

    def test_all_tiny_outgoing_modes_widths_sizes_and_full_target_oracles(self):
        total = independent = 0
        for n in range(5):
            for graph in graphs(n):
                for kind, k in product(KINDS, range(-1, n + 2)):
                    p = LongestWalk(graph, k, kind)
                    expected = tuple(oracle_models(p))
                    for mode, three in product(("direct", "compact"), (False, True)):
                        r = longest_walk_to_cnf(
                            p, domain_encoding=mode, width_three=three
                        )
                        self.audit(r, expected)
                        if r.target.nvars <= 12:
                            self.assertEqual(
                                set(oracle_models(r.target)), set(models(r.target))
                            )
                            independent += 1
                        total += 1
        self.assertEqual(total, 4104)
        self.assertGreater(independent, 900)

    def test_raw_direct_closed_counts_for_all_densities_and_bounds(self):
        total = 0
        for n in range(2, 8):
            es = tuple(combinations(range(n), 2))
            for m in range(len(es) + 1):
                graph = Graph(n, es[:m], False)
                for kind, k in product(KINDS, range(-1, n + 2)):
                    p = LongestWalk(graph, k, kind)
                    l = p.minimum
                    r = longest_walk_to_cnf(p)
                    q = r.target.parameters
                    if l > n:
                        self.assertEqual((q["n"], q["m"], q["L"]), (0, 1, 0))
                        continue
                    if q["n"] == 0:
                        self.assertEqual(count(p), 0)
                        continue
                    if not graph.edges:
                        self.assertFalse(p.cyclic)
                        self.assertEqual(q["n"], (n - 1).bit_length())
                        continue
                    C = comb(n, 2)
                    I = n * n + n - l
                    D = l * C + (n - l) * comb(n + 1, 2)
                    Q = max(n - l - 1, 0)
                    R = n * C
                    H = n * (n - 1) - 2 * m
                    t = n - l + 1 if p.cyclic else n - max(1, l - 1)
                    M = n + D + Q + R + (n - 1) * H + t * C
                    L = I + 2 * D + 2 * Q + 2 * R + 2 * (n - 1) * H + (3 * t - 1) * C
                    if p.cyclic:
                        M += (n - 1) * C + t * H
                        L += 2 * (n - 1) * C + (3 * t - 1) * H
                    self.assertEqual((q["n"], q["m"], q["L"]), (I, M, L))
                    total += 1
        self.assertGreater(total, 500)

    def test_edgeless_path_index_is_bijective_with_minimum_input_width(self):
        for n in range(1, 130):
            p = LongestWalk(Graph(n, (), False), -1)
            for three in (False, True):
                r = longest_walk_to_cnf(p, width_three=three)
                self.audit(r, tuple((v,) for v in range(n)))
                if not three:
                    self.assertEqual(r.target.nvars, (n - 1).bit_length())

    def test_unique_sentinel_suffix_and_rejected_padding_holes(self):
        graph = Graph(4, tuple(combinations(range(4), 2)), False)
        p = LongestWalk(graph, 1)
        for three in (False, True):
            c, encode, decode = plan(p, CircuitCNF, width_three=three)
            target = c.finish()
            for w in models(p):
                b = c.evaluate(encode(w))
                self.assertTrue(target.accepts(b))
                self.assertEqual(decode(b), w)
            for bad in ((0, 1, 4, 3), (0, 1, 0, 4), (2, 1, 0, 4)):
                bits = tuple(
                    value == a
                    for i, value in enumerate(bad)
                    for a in range(4 + int(i >= 1))
                )
                self.assertFalse(target.accepts(c.evaluate(bits)))
        self.assertEqual(count(p), 34)
        self.assertEqual(count(LongestWalk(graph, 3, "longest-cycle")), 7)

    def test_large_trees_cycles_complete_graphs_and_components_no_enumeration(self):
        star = Graph(100, tuple((0, i) for i in range(1, 100)), False)
        line = Graph(100, tuple((i, i + 1) for i in range(99)), False)
        circle = Graph(100, tuple((i, (i + 1) % 100) for i in range(100)), False)
        complete = Graph(100, tuple(combinations(range(100), 2)), False)
        with patch(
            "np.families.walks.models", side_effect=AssertionError("enumeration")
        ):
            self.assertEqual(
                [count(LongestWalk(star, k)) for k in (1, 2, 3, 4)],
                [5050, 4950, 4851, 0],
            )
            self.assertEqual(count(LongestWalk(line, 50)), 1326)
            self.assertEqual(count(LongestWalk(circle, 50)), 5100)
            self.assertEqual(count(LongestWalk(circle, 50, "longest-cycle")), 1)
            self.assertEqual(count(LongestWalk(star, 0, "longest-cycle")), 0)
            self.assertEqual(count(LongestWalk(complete, 100)), factorial(100) // 2)
            self.assertEqual(
                count(LongestWalk(complete, 100, "longest-cycle")), factorial(99) // 2
            )
        disjoint = Graph(7, ((0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)), False)
        self.assertEqual(count(LongestWalk(disjoint, 3, "longest-cycle")), 2)
        self.assertEqual(count(LongestWalk(disjoint, 1)), 19)
        with self.assertRaises(ValueError):
            oracle_models(LongestWalk(complete, 1))

    def test_spanning_native_kernel_is_reused_without_source_metadata(self):
        graph = Graph(5, ((0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 2)), False)
        from np.graphs import cycles
        from np.rubin import paths

        with patch("np.families.walks.cycles", wraps=cycles) as cyclic:
            self.assertEqual(
                set(models(LongestWalk(graph, 5, "longest-cycle"))),
                set(oracle_models(LongestWalk(graph, 5, "longest-cycle"))),
            )
            self.assertTrue(cyclic.called)
        with patch("np.families.walks.paths", wraps=paths) as linear:
            self.assertEqual(
                set(models(LongestWalk(graph, 5))),
                set(oracle_models(LongestWalk(graph, 5))),
            )
            self.assertTrue(linear.called)

    def test_vertex_relabeling_and_cycle_rotation_reversal_conventions(self):
        permutation = (2, 0, 3, 1)
        for graph in graphs(4):
            g = Graph(
                4,
                tuple((permutation[a], permutation[b]) for a, b in graph.edges),
                False,
            )
            for kind in KINDS:
                p = LongestWalk(graph, 1, kind)
                q = LongestWalk(g, 1, kind)
                mapped = set()
                for w in models(p):
                    row = tuple(permutation[v] for v in w)
                    if p.cyclic:
                        i = row.index(min(row))
                        row = row[i:] + row[:i]
                        if row[1] > row[-1]:
                            row = (row[0],) + tuple(reversed(row[1:]))
                    elif row[0] > row[-1]:
                        row = tuple(reversed(row))
                    mapped.add(row)
                self.assertEqual(mapped, set(models(q)))

    def test_frontier_deduplication_and_bad_options(self):
        graph = Graph(5, ((0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 2)), False)
        for kind, three in product(KINDS, (False, True)):
            p = LongestWalk(graph, 3, kind)
            rs = longest_walk_cnf_frontier(p, width_three=three)
            self.assertTrue(rs)
            costs = [
                tuple(r.target.parameters[k] for k in ("n", "m", "L", "k")) for r in rs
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
            longest_walk_to_cnf(p, domain_encoding="bad")

    def test_validation_signed_wide_bounds_and_constructor_independence(self):
        graph = Graph(4, tuple(combinations(range(4), 2)), False)
        for g, k, kind in (
            (None, 1, KINDS[0]),
            (Graph(1, (), True), 1, KINDS[0]),
            (graph, True, KINDS[0]),
            (graph, 1, "wrong"),
        ):
            with self.assertRaises(ValueError):
                LongestWalk(g, k, kind)
        for kind in KINDS:
            p = LongestWalk(graph, 1, kind)
            for w in ((), [0, 1], (False, 1), (0, 0), (5, 0), (2, 1, 0)):
                self.assertFalse(p.accepts(w))
            if p.cyclic:
                for w in ((0, 1), (1, 2, 0), (0, 2, 1)):
                    self.assertFalse(p.accepts(w))
            for k in (-(1 << 127), 1 << 127):
                self.audit(longest_walk_to_cnf(LongestWalk(graph, k, kind)))
        with (
            patch("np.lab.solve", side_effect=AssertionError("solver")),
            patch("np.lab.count", side_effect=AssertionError("counter")),
            patch(
                "np.rubin.path_to_cycle",
                side_effect=AssertionError("public chain"),
            ),
        ):
            for cyclic in (False, True):
                r = hamiltonian_to_longest_walk(
                    graph if cyclic else HamiltonianPath(graph), cyclic=cyclic
                )
                longest_walk_to_cnf(r.target)
        with self.assertRaises(ValueError):
            hamiltonian_to_longest_walk(Graph(2, ((0, 1),), True), cyclic=True)


if __name__ == "__main__":
    unittest.main()
