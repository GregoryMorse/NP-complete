"""Hamiltonian, closed-walk, independent-domain and exact-size transfers."""

from math import factorial
import unittest
from np.graphs import Graph
from np.families.graph_maps import GraphMapping, KINDS
from np.families.csp import FiniteCSP
from np.families.cycle_maps import closed_walk_count
from np.transforms.graph_maps import (
    csp_to_typed_map,
    csp_to_compact_map,
    csp_graph_map_choices,
)
from np.lab import models, count, oracle_models
from np.reductions import recover_count
from np.tests.test_graph_map_family import graphs


def cycle(n, directed):
    return Graph(n, tuple((i, (i + 1) % n) for i in range(n)), directed)


class GraphMapTransferTests(unittest.TestCase):
    def agree(self, p):
        expected = set(oracle_models(p))
        actual = list(models(p))
        self.assertEqual(len(actual), len(set(actual)))
        self.assertEqual(set(actual), expected)
        self.assertEqual(count(p), len(expected))

    def test_spanning_cycle_embeddings_all_small_hosts_and_induced_edges(self):
        for directed, orders in ((False, range(3, 6)), (True, range(2, 5))):
            for n in orders:
                pattern = cycle(n, directed)
                for host in graphs(n, directed):
                    for kind in (
                        "subgraph-isomorphism",
                        "induced-subgraph-isomorphism",
                    ):
                        self.agree(GraphMapping(pattern, host, kind))
        host = cycle(100, False)
        for kind in ("subgraph-isomorphism", "induced-subgraph-isomorphism"):
            p = GraphMapping(host, host, kind)
            self.assertEqual(count(p), 200)
            actual = list(models(p))
            self.assertEqual(len(actual), 200)
            self.assertTrue(all(p.accepts(w) for w in actual))

    def test_closed_walk_counts_both_arithmetic_backends_and_raw_multiplicity(self):
        for directed in (False, True):
            hosts = tuple(g for n in range(4) for g in graphs(n, directed))
            for length in range(3, 8):
                for host in hosts:
                    self.agree(GraphMapping(cycle(length, directed), host))
        host = Graph(3, ((0, 1), (0, 2), (1, 2)), False)
        self.assertEqual(count(GraphMapping(cycle(100, False), host)), (1 << 100) + 2)
        self.assertEqual(
            count(GraphMapping(cycle(1000, False), Graph(2, ((0, 1),), False))), 2
        )
        c = cycle(6, False)
        self.assertEqual([count(GraphMapping(c, c, k)) for k in KINDS], [132, 12, 12])
        with self.assertRaises(ValueError):
            closed_walk_count(host, -1)

    def test_independent_typed_domains_large_exact_counts_and_scenario_choices(self):
        source = FiniteCSP(((0, 1),) * 100, ())
        for kind in KINDS:
            reduction = csp_to_typed_map(source, target_id=kind)
            self.assertEqual(count(reduction.target), 1 << 100)
            first = next(models(reduction.target))
            self.assertEqual(reduction.decode(first), (0,) * 100)
        compact = csp_to_compact_map(source)
        total = count(compact.target)
        self.assertEqual(total, factorial(100) * (1 << 100))
        self.assertEqual(recover_count(compact, total), 1 << 100)
        for n in (0, 1):
            self.assertEqual(
                len(csp_graph_map_choices(FiniteCSP(((0, 1),) * n, ()))), 1
            )
        choices = csp_graph_map_choices(FiniteCSP(((0, 1),) * 2, ()))
        self.assertEqual(len(choices), 2)
        self.assertEqual([count(r.target) for r in choices], [4, 8])
        self.assertEqual(len(csp_graph_map_choices(FiniteCSP(((),), ()))), 1)


if __name__ == "__main__":
    unittest.main()
