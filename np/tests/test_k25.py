"""Independent native counts, functional extensions, and every K25 cell."""

import itertools as it
import random
import unittest
from dataclasses import replace
from np.domains25 import *
from np.reductions25 import *
from np.verifier25 import domain_to_cnf, ArithmeticCircuit, plan, statistics
from np.circuits import CircuitCNF
from np.registry import registry, build_reduction, expansion_gate
from np.routing import (
    route_coverage,
    count_recovery_coverage,
    exact_variant_coverage,
    build_route,
    build_path,
    compose_reductions,
)
from np.reductions import count_factor, recover_count
from np.verify import audit_witnesses
from np.tests.test_classic import witnesses, classic_examples
from np.classic import ExactCover, BinaryILP, VertexSubset
from np.solvers import models as sat_models
from np.oracles import brute_models
from np.rubin import HamiltonianPath, brute_paths
from np.tsp import TSP
from np.set_cover import BoundedSetSystem


def examples():
    from np.testing.fixtures import examples as shared_examples

    return shared_examples()


def boundary_examples(true):
    from np.testing.fixtures import boundary_examples as shared_boundaries

    return shared_boundaries(true)


class K25Tests(unittest.TestCase):
    def audit(self, r):
        return audit_witnesses(r, witnesses(r.source, oracle=True), witnesses(r.target))

    def test_every_new_primitive_with_nontrivial_native_endpoint_counts(self):
        fixtures = examples()
        for entry in registry()["implementations"]:
            if entry.get("k25_family"):
                with self.subTest(variant=entry["id"]):
                    self.audit(build_reduction(entry["id"], fixtures[entry["source"]]))

    def test_unique_or_gadget_all_boundary_truths_and_all_helper_colors(self):
        edges = OR_EDGES + ((0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (2, 5))
        for x, y, z in it.product((0, 1), repeat=3):
            extensions = [
                h
                for h in it.product(range(3), repeat=3)
                if all(
                    ((0, 1, 2, x, y, z) + h)[a] != ((0, 1, 2, x, y, z) + h)[b]
                    for a, b in edges
                )
            ]
            self.assertEqual(len(extensions), int(z == (x or y)))
            if extensions:
                self.assertEqual(extensions[0], OR_HELPERS[bool(x), bool(y)])

    def test_sat_numeric_coloring_and_domination_raw_clause_boundaries(self):
        cases = [
            CNF(0, ()),
            CNF(0, ((),)),
            CNF(3, ()),
            CNF(3, tuple(it.product((-1, 1), (-2, 2), (-3, 3)))),
        ]
        literals = (1, 2, -1, -2)
        cases += [
            CNF(2, (c,)) for size in range(4) for c in it.product(literals, repeat=size)
        ]
        cases += [
            CNF(2, cs)
            for cs in it.combinations(
                ((1,), (-1,), (2,), (-2,), (1, 2), (-1, 2), (1, -2), (-1, -2)), 2
            )
        ]
        for f in cases:
            for factory in (sat_to_subset_sum, sat_to_dominating):
                self.audit(factory(f))
            for kind in ("normalized-3-coloring", "3-coloring"):
                self.audit(sat_to_coloring(f, target_id=kind))
        self.assertEqual(
            recover_count(sat_to_coloring(CNF(0, ()), target_id="3-coloring"), 6), 1
        )

    def test_numeric_native_counts_and_partition_zero_item_bijections(self):
        for n in range(5):
            for items in it.product(range(3), repeat=n):
                for target in range(sum(items) + 2):
                    p = SubsetSum(items, target, 2, width((target,)))
                    expected = set(brute(p))
                    self.assertEqual(set(models(p)), expected)
                    self.assertEqual(count(p), len(expected))
                    self.audit(sum_to_partition(p))
                    self.audit(sum_to_knapsack(p))
        for n in range(5):
            for items in it.product((1, 2, 3), repeat=n):
                p = Partition(items, 2)
                self.assertEqual(set(models(p)), set(brute(p)))
                self.assertEqual(count(p), len(set(brute(p))))
                self.audit(partition_to_sum(p))
        rng = random.Random(25)
        for _ in range(100):
            n = rng.randrange(6)
            p = Knapsack(
                tuple(rng.randrange(4) for _ in range(n)),
                tuple(rng.randrange(4) for _ in range(n)),
                rng.randrange(10),
                rng.randrange(10),
                2,
                2,
                4,
                4,
            )
            self.assertEqual(set(models(p)), set(brute(p)))
            self.assertEqual(count(p), len(set(brute(p))))
            self.audit(numeric_to_ilp(p, source_id="knapsack"))

    def test_graph_native_solvers_and_verifiers_exhaustive_small_graphs(self):
        for n in range(5):
            edges = tuple(it.combinations(range(n), 2))
            for mask in range(1 << len(edges)):
                graph = Graph(
                    n, tuple(e for j, e in enumerate(edges) if mask & (1 << j)), False
                )
                for threshold in range(-1, n + 2):
                    for p in (
                        MaxCut(graph, threshold),
                        DominatingSet(graph, threshold),
                    ):
                        actual = list(models(p))
                        expected = set(brute(p))
                        self.assertEqual(len(actual), len(set(actual)))
                        self.assertEqual(set(actual), expected)
                        if n <= 3:
                            self.audit(
                                cut_to_ilp(p)
                                if isinstance(p, MaxCut)
                                else dominating_to_cover(p)
                            )
                if n <= 3:
                    for k in range(4):
                        for normalized in (False, True):
                            p = Coloring(
                                graph,
                                k,
                                kind="normalized-graph-coloring"
                                if normalized
                                else "graph-coloring",
                            )
                            self.assertEqual(set(models(p)), set(brute(p)))
                            for three in (False, True):
                                self.audit(
                                    domain_to_cnf(
                                        p, source_id=p.kind, width_three=three
                                    )
                                )

    def test_steiner_edge_trees_nonminimal_zero_cost_and_exact_cover(self):
        for n in range(4):
            edges = tuple(it.combinations(range(n), 2))
            for mask in range(1 << len(edges)):
                graph = Graph(
                    n, tuple(e for j, e in enumerate(edges) if mask & (1 << j)), False
                )
                for terminals in it.chain.from_iterable(
                    it.combinations(range(n), r) for r in range(n + 1)
                ):
                    for budget in range(len(graph.edges) + 2):
                        p = SteinerTree(
                            graph,
                            (1,) * len(graph.edges),
                            terminals,
                            budget,
                            1,
                            width((budget,)),
                        )
                        self.assertEqual(set(models(p)), set(brute(p)))
                        if budget in (0, len(graph.edges)):
                            self.audit(domain_to_cnf(p, source_id="steiner-tree"))
        for u in range(3):
            rows = tuple(
                tuple(i for i in range(u) if mask & (1 << i)) for mask in range(1 << u)
            )
            for t in range(4):
                for sets in it.product(rows, repeat=t):
                    self.audit(exact_to_steiner(ExactCover(u, sets)))

    def test_maxsat_all_full_three_literal_clause_subsets_and_weighted_boundaries(self):
        clauses = tuple(it.product((-1, 1), (-2, 2), (-3, 3)))
        for mask in range(256):
            f = CNF(3, tuple(c for j, c in enumerate(clauses) if mask & (1 << j)))
            for q in (0, len(f.clauses), len(f.clauses) + 1):
                p = MaxSAT(f, q)
                self.assertEqual(set(models(p)), set(brute(p)))
                self.audit(domain_to_cnf(p, source_id="maxsat"))
        f = CNF(2, ((), (1,), (-1, 2), (1, 1, -1)))
        for hard in it.product((False, True), repeat=4):
            for budget in (0, 1, 3, 7, 8):
                p = WeightedMaxSAT(f, (1, 0, 2, 4), hard, budget, 3, 4)
                self.assertEqual(set(models(p)), set(brute(p)))
                for three in (False, True):
                    self.audit(
                        domain_to_cnf(
                            p, source_id="weighted-partial-maxsat", width_three=three
                        )
                    )

    def test_path_cycle_both_directions_empty_singleton_endpoints_and_reversal(self):
        for n in range(4):
            arcs = tuple((a, b) for a in range(n) for b in range(n) if a != b)
            for mask in range(1 << len(arcs)):
                graph = Graph(
                    n, tuple(e for j, e in enumerate(arcs) if mask & (1 << j))
                )
                for fn in (
                    cycle_to_st_path,
                    cycle_to_directed_path,
                    directed_cycle_to_undirected_path,
                ):
                    self.audit(fn(graph))
                p = HamiltonianPath(graph)
                for three in (False, True):
                    self.audit(
                        domain_to_cnf(
                            p, source_id="directed-hamiltonian-path", width_three=three
                        )
                    )
                for s, t in it.product(range(n), repeat=2):
                    p = STPath(graph, s, t)
                    self.assertEqual(set(models(p)), set(brute(p)))
                    self.audit(st_path_to_cycle(p))
                    if n <= 2:
                        self.audit(
                            domain_to_cnf(p, source_id="st-directed-hamiltonian-path")
                        )
        for n in range(4):
            edges = tuple(it.combinations(range(n), 2))
            for mask in range(1 << len(edges)):
                p = HamiltonianPath(
                    Graph(
                        n,
                        tuple(e for j, e in enumerate(edges) if mask & (1 << j)),
                        False,
                    )
                )
                self.audit(
                    domain_to_cnf(
                        p, source_id="undirected-hamiltonian-path", width_three=True
                    )
                )

    def test_sat_cut_functional_penalties_and_signed_wire_counts(self):
        for f in (
            CNF(0, ()),
            CNF(0, ((),)),
            CNF(3, ()),
            CNF(1, ((1,),)),
            CNF(1, ((-1,),)),
            CNF(1, ((1,), (-1,))),
            CNF(2, ((1, 2),)),
            CNF(2, ((-1, 2),)),
            CNF(2, ((1, -1),)),
            CNF(1, ((1, 1),)),
            CNF(2, ((1, 2), (-1,))),
        ):
            self.audit(sat_to_cut(f))
        for x, y, z in it.product((0, 1), repeat=3):
            a, b, t = 1 - x, 1 - y, 1 - z
            penalty = a * b - 2 * a * t - 2 * b * t + 3 * t
            self.assertGreaterEqual(penalty, 0)
            self.assertEqual(penalty == 0, z == (x or y))

    def test_all_625_raw_recoverable_and_625_exact_variant_cells(self):
        for coverage in (count_recovery_coverage(25), exact_variant_coverage(25)):
            self.assertEqual(coverage["covered_cells"], 625)
            for true in (False, True):
                fixtures = boundary_examples(true)
                for cell in coverage["cells"]:
                    with self.subTest(
                        track=coverage["counting_track"],
                        true=true,
                        source=cell["source"],
                        target=cell["target"],
                    ):
                        p = fixtures[cell["source"]]
                        if cell["status"] == "direct":
                            r = build_reduction(cell["direct_variants"][0], p)
                        elif cell["status"] == "identity":
                            r = build_path(cell["source"], [], p)
                        else:
                            r = build_route(cell["composed_fallbacks"][0], p)
                        self.audit(r)
                        if (
                            coverage["problem_variants"]
                            == "explicit_normalized_variants"
                        ):
                            self.assertEqual(r.counting, "bijective")
        gate = expansion_gate(25)
        self.assertFalse(gate["parsimony_passed"])
        self.assertTrue(gate["expansion_passed"])

    def test_bit_widths_palette_size_strict_inputs_and_count_contract_failures(self):
        p = SubsetSum((0, 2**127, 2**127), 2**127, 128, 128)
        self.audit(numeric_to_ilp(p, source_id="subset-sum"))
        self.audit(sum_to_partition(p))
        p = Coloring(Graph(1, (), False), 2**128)
        self.assertEqual(count(p), 2**128)
        self.assertEqual(count(Coloring(Graph(3, (), False), 2**128)), 2**384)
        self.assertEqual(
            count(Coloring(Graph(100, (), False), 2, kind="normalized-graph-coloring")),
            2**99,
        )
        r = domain_to_cnf(p, source_id=p.kind)
        self.assertLess(r.target.nvars, 1000)
        for color in (0, 1, 2**127, 2**128 - 1):
            self.assertEqual(r.decode(r.encode((color,))), (color,))
        for three in (False, True):
            p = WeightedMaxSAT(CNF(1, ((1,),)), (2**127,), (False,), 2**126, 128, 127)
            self.audit(
                domain_to_cnf(p, source_id="weighted-partial-maxsat", width_three=three)
            )
        with self.assertRaises(ValueError):
            Partition((0,), 1)
        with self.assertRaises(ValueError):
            SteinerTree(Graph(2, (), False), (), (1, True), 0, 1, 1)
        with self.assertRaises(ValueError):
            SubsetSum((True,), 0, 1, 1)
        r = sat_to_coloring(CNF(0, ()), target_id="3-coloring")
        with self.assertRaises(ValueError):
            recover_count(r, 7)
        with self.assertRaises(AssertionError):
            self.audit(replace(r, metadata=r.metadata | dict(count_factor=3)))
        with self.assertRaises(AssertionError):
            self.audit(replace(r, counting="bijective"))

    def test_uniform_factors_compose_and_compact_cycle_scenario(self):
        from np.hamiltonian import (
            directed_to_undirected,
            undirected_to_directed_bijective,
        )

        g = Graph(3, ((0, 1), (0, 2), (1, 2)), False)
        a = undirected_to_directed_counted(g)
        b = directed_to_undirected(a.target)
        c = undirected_to_directed_counted(b.target)
        r = compose_reductions((a, b, c))
        result = self.audit(r)
        self.assertEqual(
            (result.source_count, result.target_count, count_factor(r)), (1, 4, 4)
        )
        self.assertEqual(recover_count(r, 4), 1)
        for n in range(3, 6):
            g = Graph(n, tuple(it.combinations(range(n), 2)), False)
            options = undirected_cycle_options(g)
            self.assertEqual(
                [r.counting for r in options],
                ["bijective"] if n == 3 else ["bijective", "constant_factor"],
            )
            factor = undirected_to_directed_counted(g)
            exact = undirected_to_directed_bijective(g)
            self.audit(factor)
            if n == 3:
                self.assertGreater(factor.target.size.edges, exact.target.size.edges)
            else:
                self.assertLess(factor.target.size.vertices, exact.target.size.vertices)
                self.assertLess(factor.target.size.edges, exact.target.size.edges)
        self.assertEqual(len(undirected_cycle_options(Graph(2, (), False))), 1)

    def test_explicit_relations_cannot_be_silently_relabelled(self):
        g = Graph(2, ((0, 1),), False)
        normalized = Coloring(g, 3, kind="normalized-3-coloring")
        with self.assertRaises(ValueError):
            build_reduction("K25-verifier-3-coloring-sat", normalized)
        with self.assertRaises(ValueError):
            domain_to_cnf(normalized, source_id="3-coloring")
        with self.assertRaises(ValueError):
            numeric_to_ilp(SubsetSum((1,), 1, 1, 1), source_id="knapsack")
        with self.assertRaises(ValueError):
            sat_to_coloring(CNF(4, ((1, 2, 3, 4),)), source_id="3sat")
        p = SteinerTree(g, (0,), iter((0, 1)), 0, 1, 1)
        self.assertEqual(p.terminals, (0, 1))
        self.assertEqual(count(p), 1)
        self.assertEqual(len(sat_to_subset_sum(CNF(2, ((1, 2),))).target.items), 5)
        self.assertEqual(
            len(sum_to_partition(SubsetSum((0, 1, 2), 1, 2, 1)).target.items), 5
        )


if __name__ == "__main__":
    unittest.main()
