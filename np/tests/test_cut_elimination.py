"""Exact score/count ties, threshold fallback and all small graph cut vectors."""

import itertools as it
import unittest
from np.families.factor_engine import Factor, maximize
from np.families.cuts import MaxCut
from np.graphs import Graph
from np.lab import models, count, oracle_models
from np.model import CNF
from np.transforms.cuts import sat_to_cut
from np.verify import audit_witnesses


class CutEliminationTests(unittest.TestCase):
    def test_every_graph_through_five_vertices_thresholds_and_full_witnesses(self):
        for n in range(6):
            edges = tuple(it.combinations(range(n), 2))
            for mask in range(1 << len(edges)):
                graph = Graph(
                    n, tuple(e for j, e in enumerate(edges) if mask & (1 << j)), False
                )
                for k in range(-1, len(graph.edges) + 2):
                    p = MaxCut(graph, k)
                    expected = set(oracle_models(p))
                    actual = list(models(p))
                    self.assertEqual(len(actual), len(set(actual)))
                    self.assertEqual(set(actual), expected)
                    self.assertEqual(count(p), len(expected))

    def test_score_semiring_preserves_ties_and_width_limit_has_no_partial_claim(self):
        factors = [
            Factor(
                (0, 1),
                {
                    pair: (int(pair[0] != pair[1]), 1)
                    for pair in it.product((0, 1), repeat=2)
                },
            )
        ]
        result = maximize((0, 1, 2), factors)
        self.assertEqual((result.score, result.count), (1, 4))
        self.assertEqual(len(list(result.assignments())), 4)
        fixed = maximize((0, 1, 2), factors, fixed={0: 0})
        self.assertEqual((fixed.score, fixed.count), (1, 2))
        self.assertTrue(all(w[0] == 0 and w[1] == 1 for w in fixed.assignments()))
        self.assertIsNone(maximize((0, 1), factors, max_width=0))
        self.assertEqual(maximize(tuple(range(100)), []).count, 1 << 100)

    def test_signed_wire_instances_and_nontrivial_cnf_conjunctions(self):
        for p in (
            CNF(3, ((1, 2, 3), (-1, 2), (-2, -3))),
            CNF(3, ((1, 2), (-1, 2), (1, -2), (-1, -2))),
            CNF(4, ((1, 2), (2, 3), (3, 4), (-4, -1))),
        ):
            r = sat_to_cut(p)
            result = audit_witnesses(r, oracle_models(p), models(r.target))
            self.assertEqual(count(r.target), result.source_count)
        self.assertEqual(count(MaxCut(Graph(100, (), False), 0)), 1 << 99)


if __name__ == "__main__":
    unittest.main()
