"""Native structural transfer checks the graph, including relabelled near misses."""

import itertools as it
import unittest
from np.classic import ExactCover
from np.transforms.steiner import exact_to_steiner
from np.families.steiner import exact_cover_view, SteinerTree
from np.graphs import Graph
from np.lab import count, models, oracle_models


class SteinerTransferTests(unittest.TestCase):
    def test_small_networks_and_perturbations_against_edge_subset_oracles(self):
        for u in range(3):
            rows = tuple(
                tuple(i for i in range(u) if mask & (1 << i)) for mask in range(1 << u)
            )
            for t in range(4):
                for selected in it.product(rows, repeat=t):
                    source = ExactCover(u, selected)
                    p = exact_to_steiner(source).target
                    self.assertIsNotNone(exact_cover_view(p))
                    self.assertEqual(set(models(p)), set(oracle_models(p)))
                    self.assertEqual(count(p), count(source))
                    for budget in (p.budget + 1, max(0, p.budget - 1)):
                        q = SteinerTree(
                            p.graph,
                            p.weights,
                            p.terminals,
                            budget,
                            p.weight_bits,
                            max(1, budget.bit_length()),
                        )
                        if budget != p.budget:
                            self.assertIsNone(exact_cover_view(q))
                        self.assertEqual(set(models(q)), set(oracle_models(q)))

    def test_renaming_and_weight_mismatches_do_not_trust_gadget_labels(self):
        p = exact_to_steiner(ExactCover(2, ((0,), (1,), (0, 1), ()))).target
        permutation = (4, 0, 6, 2, 1, 5, 3)
        edges = {
            tuple(sorted((permutation[a], permutation[b]))): w
            for (a, b), w in zip(p.graph.edges, p.weights)
        }
        graph = Graph(p.graph.nvertices, tuple(edges), False)
        q = SteinerTree(
            graph,
            tuple(edges[e] for e in graph.edges),
            tuple(permutation[t] for t in p.terminals),
            p.budget,
            p.weight_bits,
            p.budget_bits,
        )
        self.assertIsNotNone(exact_cover_view(q))
        self.assertEqual(count(q), count(p))
        self.assertEqual(set(models(q)), set(oracle_models(q)))
        changed = list(q.weights)
        changed[0] += 1
        bad = SteinerTree(
            q.graph,
            tuple(changed),
            q.terminals,
            q.budget,
            max(1, max(changed).bit_length()),
            q.budget_bits,
        )
        self.assertIsNone(exact_cover_view(bad))
        self.assertEqual(set(models(bad)), set(oracle_models(bad)))

    def test_many_optional_zero_cost_leaves_count_without_enumeration(self):
        p = exact_to_steiner(ExactCover(0, ((),) * 100)).target
        self.assertEqual(count(p), 1 << 100)


if __name__ == "__main__":
    unittest.main()
