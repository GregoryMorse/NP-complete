"""Exact decision, witness and count checks for affine graph isomorphism."""

from itertools import combinations, permutations, product
from math import factorial
from random import Random
import unittest

from np.families.graph_maps import GraphMapping, count as native_count
from np.graph_isomorphism import solve_isomorphism
from np.graphs import Graph
from np.testing.graph_isomorphism import (
    colored_cfi, four_vertex_flip_graph, matching_double, matching_group_coupling,
    matching_group_lift, matching_incidence_cover,
    prism, regular_cores_with_switches, translation_ring,
)


def _graphs(n, directed):
    universe = tuple(permutations(range(n), 2) if directed else combinations(range(n), 2))
    return tuple(Graph(n, tuple(edge for i, edge in enumerate(universe) if mask >> i & 1), directed)
                 for mask in range(1 << len(universe)))


def _relabel(graph, seed):
    mapping = list(range(graph.nvertices))
    Random(seed).shuffle(mapping)
    return Graph(graph.nvertices, tuple((mapping[u], mapping[v]) for u, v in graph.edges), graph.directed), mapping


def _brute(left, right):
    target = set(right.edges)
    for mapping in permutations(range(left.nvertices)):
        edges = ((mapping[u], mapping[v]) for u, v in left.edges)
        if not left.directed:
            edges = (tuple(sorted(e)) for e in edges)
        if set(edges) == target:
            yield mapping


class GraphIsomorphismTests(unittest.TestCase):
    def test_every_small_directed_and_undirected_pair(self):
        for directed in (False, True):
            for n in range(4 if directed else 5):
                for left, right in product(_graphs(n, directed), repeat=2):
                    expected = tuple(_brute(left, right))
                    for prune, propagate in ((False, False), (True, False), (False, True)):
                        result = solve_isomorphism(left, right, count=True, orbit_pruning=prune,
                                                   matching_propagation=propagate)
                        self.assertEqual(result.solution_count, len(expected), (left, right, prune, propagate))
                        if expected:
                            self.assertIn(result.mapping, expected)
                        else:
                            self.assertIsNone(result.mapping)

    def test_uncolored_four_vertex_class_affine_at_root(self):
        left = four_vertex_flip_graph()
        right, _ = _relabel(left, 324)
        result = solve_isomorphism(left, right, count=True)
        reference = GraphMapping(left, right, "induced-subgraph-isomorphism")
        self.assertEqual(result.solution_count, native_count(reference))
        self.assertEqual(result.solution_count, 4)
        self.assertTrue(reference.accepts(result.mapping))
        self.assertEqual((result.nodes, result.branches, result.largest_affine_cell), (1, 0, 4))

    def test_colored_cfi_exact_counts_and_global_inconsistency(self):
        for size in (3, 4, 6):
            base = prism(size)
            left, colors = colored_cfi(base)
            right, _ = colored_cfi(base, twisted_edge=base.edges[0])
            with self.subTest(size=size):
                witness, permutation = _relabel(left, 733)
                recolored = tuple(colors[permutation.index(i)] for i in range(len(colors)))
                matched = solve_isomorphism(left, witness, left_colors=colors, right_colors=recolored, count=True)
                self.assertEqual(matched.solution_count, 1 << (size + 1))
                self.assertEqual((matched.nodes, matched.largest_affine_cell), (1, 4))
                self.assertTrue(GraphMapping(left, witness, "induced-subgraph-isomorphism").accepts(matched.mapping))
                self.assertTrue(all(colors[i] == recolored[v] for i, v in enumerate(matched.mapping)))
                denied = solve_isomorphism(left, right, left_colors=colors, right_colors=colors, count=True)
                self.assertEqual((denied.mapping, denied.solution_count, denied.affine_finishes), (None, 0, 1))
                self.assertEqual((denied.nodes, denied.branches, denied.largest_affine_cell), (1, 0, 4))
                if size == 3:
                    baseline = solve_isomorphism(left, right, left_colors=colors, right_colors=colors,
                                                 count=True, affine_cell_limit=0)
                    self.assertEqual(baseline.solution_count, 0)
                    self.assertGreater(baseline.nodes, denied.nodes)

    def test_search_and_affine_finishes_combine_without_losing_maps(self):
        cycle = Graph(6, tuple((u, (u + 1) % 6) for u in range(6)), False)
        result = solve_isomorphism(cycle, cycle, count=True)
        self.assertEqual((result.solution_count, result.affine_finishes, result.largest_affine_cell), (12, 6, 2))
        self.assertTrue(GraphMapping(cycle, cycle, "induced-subgraph-isomorphism").accepts(result.mapping))
        decision = solve_isomorphism(cycle, cycle)
        self.assertIsNotNone(decision.mapping)
        self.assertIsNone(decision.solution_count)
        self.assertLess(decision.nodes, result.nodes)

    def test_uncolored_growing_classes_close_at_root(self):
        for bits in (3, 4, 6):
            graph = translation_ring(bits)
            renamed, _ = _relabel(graph, 781)
            result = solve_isomorphism(graph, renamed, count=True)
            reference = GraphMapping(graph, renamed, "induced-subgraph-isomorphism")
            self.assertEqual(result.solution_count, 1 << bits)
            self.assertTrue(reference.accepts(result.mapping))
            self.assertEqual((result.nodes, result.branches, result.largest_affine_cell), (1, 0, 1 << bits))

            twisted, _ = _relabel(translation_ring(bits, twisted=True), 927)
            denied = solve_isomorphism(graph, twisted, count=True)
            self.assertEqual((denied.mapping, denied.solution_count), (None, 0))
            self.assertEqual((denied.nodes, denied.branches, denied.largest_affine_cell), (1, 0, 1 << bits))
            if bits == 3:
                for target, expected in ((renamed, 1 << bits), (twisted, 0)):
                    bounded = solve_isomorphism(graph, target, count=True, separating_rows=False)
                    self.assertEqual(bounded.solution_count, expected)
                    self.assertGreater(bounded.nodes, 1)

    def test_separating_row_does_not_assume_an_elementary_abelian_group(self):
        cycle = Graph(3, ((0, 1), (1, 2), (2, 0)), True)
        result = solve_isomorphism(cycle, cycle, count=True, affine_cell_limit=2)
        self.assertEqual(result.solution_count, 3)
        self.assertEqual(result.affine_finishes, 0)
        self.assertGreater(result.branches, 0)

    def test_exponential_branching_fixture_and_certified_swaps(self):
        for switches in (1, 3, 5):
            left, right, swaps = regular_cores_with_switches(switches)
            self.assertEqual(left.nvertices, 8 * switches + 18)
            self.assertEqual(len(left.edges), 16 * switches + 89)
            self.assertEqual(max(map(len, left.adjacency)), 18)
            host = GraphMapping(right, right, "induced-subgraph-isomorphism")
            self.assertTrue(all(host.accepts(swap) for swap in swaps))

            baseline = solve_isomorphism(left, right)
            self.assertIsNone(baseline.mapping)
            self.assertGreaterEqual(baseline.nodes, (1 << (switches + 1)) - 1)
            pruned = solve_isomorphism(left, right, orbit_pruning=True, count=True)
            self.assertEqual(pruned.solution_count, 0)
            self.assertLess(pruned.nodes, baseline.nodes)

        left, _, _ = regular_cores_with_switches(3)
        relabeled, _ = _relabel(left, 333)
        witness = solve_isomorphism(left, relabeled, orbit_pruning=True, count=True)
        baseline = solve_isomorphism(left, relabeled, count=True)
        self.assertEqual(witness.solution_count, baseline.solution_count)
        self.assertEqual(witness.solution_count, 192 * (1 << 3))
        self.assertLess(witness.nodes, baseline.nodes)
        self.assertTrue(GraphMapping(left, relabeled, "induced-subgraph-isomorphism").accepts(witness.mapping))

    def test_certified_local_swaps_have_an_exponential_obstruction(self):
        for switches in (2, 4, 5):
            left, right, swaps = regular_cores_with_switches(switches, arm_length=2)
            self.assertEqual(left.nvertices, 12 * switches + 18)
            host = GraphMapping(right, right, "induced-subgraph-isomorphism")
            self.assertTrue(all(host.accepts(swap) for swap in swaps))
            result = solve_isomorphism(left, right, orbit_pruning=True)
            self.assertIsNone(result.mapping)
            self.assertGreaterEqual(result.nodes, (1 << (switches + 1)) - 1)


    def test_nonabelian_matching_components_and_exact_multiplicity(self):
        for dimension, copies in ((1, 1), (1, 8), (2, 1)):
            source = matching_group_lift(dimension, copies=copies)
            target, _ = _relabel(source, 786)
            result = solve_isomorphism(source, target, count=True, matching_propagation=True)
            self.assertEqual(result.solution_count, factorial(copies) * (6 ** dimension) ** copies)
            self.assertTrue(GraphMapping(source, target, "induced-subgraph-isomorphism").accepts(result.mapping))
            self.assertEqual((result.nodes, result.branches, result.matching_finishes), (1, 0, 1))
            different = matching_group_lift(dimension, copies=copies, change_order=True)
            denied = solve_isomorphism(source, different, count=True, matching_propagation=True)
            self.assertEqual((denied.mapping, denied.solution_count, denied.matching_finishes), (None, 0, 1))

    def test_complete_cross_component_blocks_in_a_digraph(self):
        matching = tuple((u, u + 3) for u in range(3))
        between = tuple((u + 3, v) for u in range(3) for v in range(3) if u != v)
        graph = Graph(6, matching + between, True)
        colors = (0, 0, 0, 1, 1, 1)
        result = solve_isomorphism(graph, graph, left_colors=colors, right_colors=colors,
                                   count=True, matching_propagation=True)
        self.assertEqual((result.solution_count, result.nodes, result.matching_finishes), (6, 1, 1))
        self.assertTrue(GraphMapping(graph, graph, "induced-subgraph-isomorphism").accepts(result.mapping))

    def test_general_graphs_encode_into_matching_pairs(self):
        graph = Graph(4, ((0, 1), (1, 2), (2, 3), (3, 0)), False)
        target, _ = matching_double(graph, twin_count=4)
        from np.graph_isomorphism import _cells, _neighborhoods, _refine
        from np.isomorphism_matchings import _components, _cross_blocks, _transitions

        neighborhoods = _neighborhoods(target)
        labels = ((0,) * target.nvertices,) * 2
        colors, _ = _refine((neighborhoods, neighborhoods), labels)
        cells, _ = _cells((colors, colors))
        pieces, owner = _components(_transitions(target, colors, cells), cells)
        self.assertEqual([len(piece) for piece in pieces], [2] * 16)
        self.assertTrue(_cross_blocks(target, colors, cells, pieces, owner)[2])
        self.assertEqual(target.nvertices, 2 * 4 * graph.nvertices + 5)
        self.assertEqual(len(target.edges), 2 * 4**2 * len(graph.edges) + 3 * 4 * graph.nvertices + 4)

        for source in (Graph(0, (), False), Graph(2, (), False), Graph(3, ((0, 1), (1, 2)), False)):
            mate, _ = _relabel(source, 218)
            a, factor = matching_double(source, twin_count=2)
            b, _ = matching_double(mate, twin_count=2)
            original = solve_isomorphism(source, mate, count=True).solution_count
            expanded = solve_isomorphism(a, b, count=True, matching_propagation=True, orbit_pruning=True)
            self.assertEqual(expanded.solution_count, original * factor)
            self.assertTrue(GraphMapping(a, b, "induced-subgraph-isomorphism").accepts(expanded.mapping))

    def test_forest_of_single_vertex_components(self):
        graph = Graph(7, ((0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6)), False)
        mate, _ = _relabel(graph, 451)
        result = solve_isomorphism(graph, mate, count=True, matching_propagation=True)
        self.assertEqual((result.solution_count, result.nodes, result.matching_finishes), (8, 1, 1))
        self.assertTrue(GraphMapping(graph, mate, "induced-subgraph-isomorphism").accepts(result.mapping))

    def test_mixed_matching_forest_interfaces_and_exact_counts(self):
        cases = (
            (Graph(2, ((0, 1),), False), 36),
            (Graph(4, ((0, 1), (1, 2), (2, 3)), False), 4 * 3**4),
            (Graph(4, ((0, 1), (0, 2), (0, 3)), True), factorial(3) * 2 * 3**4),
            (Graph(6, ((0, 1), (2, 3), (4, 5)), False), factorial(3) * 36**3),
        )
        for quotient, expected in cases:
            left = matching_group_coupling(quotient)
            right, _ = _relabel(left, 296)
            result = solve_isomorphism(left, right, count=True, matching_propagation=True)
            self.assertEqual((result.solution_count, result.nodes, result.matching_finishes), (expected, 1, 1))
            self.assertTrue(GraphMapping(left, right, "induced-subgraph-isomorphism").accepts(result.mapping))

            changed, _ = _relabel(matching_group_coupling(quotient, changed_edge=quotient.edges[0]), 844)
            denied = solve_isomorphism(left, changed, count=True, matching_propagation=True)
            self.assertEqual((denied.mapping, denied.solution_count, denied.nodes, denied.matching_finishes),
                             (None, 0, 1, 1))
            if quotient.nvertices == 2:
                self.assertEqual(solve_isomorphism(left, right, count=True).solution_count, expected)

    def test_general_isomorphism_encodes_in_a_two_degenerate_matching_quotient(self):
        from np.graph_isomorphism import _cells, _neighborhoods, _refine
        from np.isomorphism_forests import coupling_forest
        from np.isomorphism_matchings import _components, _cross_blocks, _transitions

        graph = Graph(3, ((0, 1), (1, 2), (0, 2)), False)
        encoded, factor = matching_incidence_cover(graph)
        self.assertEqual((encoded.nvertices, len(encoded.edges), factor), (41, 100, 2**3 * 6**3))
        neighbors = _neighborhoods(encoded)
        labels = ((0,) * encoded.nvertices,) * 2
        colors, _ = _refine((neighbors, neighbors), labels)
        cells, _ = _cells((colors, colors))
        components, owner = _components(_transitions(encoded, colors, cells), cells)
        self.assertEqual([len(group) for group in components], [2] * 18)
        _, _, links = _cross_blocks(encoded, colors, cells, components, owner)
        self.assertIsNone(coupling_forest(len(components), links))
        order = set(range(len(components)))
        edges = {tuple(sorted(pair)) for pair in links}
        while order:
            small = next((u for u in order if sum(u in edge for edge in edges) <= 2), None)
            self.assertIsNotNone(small)
            order.remove(small)
            edges = {edge for edge in edges if small not in edge}

        base = Graph(2, ((0, 1),), False)
        doubled, factor = matching_incidence_cover(base)
        mate, _ = _relabel(doubled, 712)
        result = solve_isomorphism(doubled, mate, count=True, matching_propagation=True, orbit_pruning=True)
        self.assertEqual(result.solution_count, 2 * factor)
        self.assertTrue(GraphMapping(doubled, mate, "induced-subgraph-isomorphism").accepts(result.mapping))

    def test_nonbinary_groups_and_width_mismatch(self):
        first = Graph(4, ((0, 1), (1, 2), (2, 3), (3, 0)), False)
        result = solve_isomorphism(first, first, count=True)
        self.assertEqual(result.solution_count, 8)
        self.assertGreater(result.branches, 0)
        self.assertEqual(result.largest_affine_cell, 2)
        self.assertEqual(solve_isomorphism(first, Graph(5, (), False), count=True).solution_count, 0)
        self.assertEqual(solve_isomorphism(Graph(0, (), False), Graph(0, (), False), count=True).mapping, ())
        empty = Graph(20, (), False)
        self.assertEqual(solve_isomorphism(empty, empty, count=True).solution_count, factorial(20))
        self.assertEqual(solve_isomorphism(empty, empty, left_colors=(1,) * 20, count=True).solution_count, 0)
        with self.assertRaises(ValueError):
            solve_isomorphism(first, first, affine_cell_limit=7)
        with self.assertRaises(ValueError):
            solve_isomorphism(first, first, left_colors=(0,))


if __name__ == "__main__":
    unittest.main()

