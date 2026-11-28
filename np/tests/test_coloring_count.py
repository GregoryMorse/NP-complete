"""Elementary chromatic counts keep labeled and normalized witnesses distinct."""

import itertools as it
import unittest

from np.families.coloring import Coloring
from np.graphs import Graph
from np.lab import count, oracle_models


class ColoringCountTests(unittest.TestCase):
    def test_all_graphs_small_palettes_and_explicit_precolors(self):
        for n in range(5):
            edges = tuple(it.combinations(range(n), 2))
            for mask in range(1 << len(edges)):
                graph = Graph(
                    n, tuple(e for i, e in enumerate(edges) if mask >> i & 1), False
                )
                for k in range(4):
                    for kind in ("graph-coloring", "normalized-graph-coloring"):
                        p = Coloring(graph, k, kind=kind)
                        self.assertEqual(count(p), len(set(oracle_models(p))))
                    if k and n:
                        for fixed in (
                            ((0, 0),),
                            ((0, 0), (n - 1, 0)) if n > 1 else ((0, 0),),
                        ):
                            p = Coloring(graph, k, fixed, "anchored-graph-coloring")
                            self.assertEqual(count(p), len(set(oracle_models(p))))

    def test_huge_palettes_and_stirling_counts_without_enumeration(self):
        p = Coloring(Graph(3, (), False), 1 << 128)
        self.assertEqual(count(p), 1 << 384)
        p = Coloring(Graph(100, (), False), 2, kind="normalized-graph-coloring")
        self.assertEqual(count(p), 1 << 99)
        graph = Graph(100, tuple(it.combinations(range(100), 2)), False)
        self.assertEqual(count(Coloring(graph, 99)), 0)
        self.assertEqual(
            count(Coloring(graph, 100, kind="normalized-graph-coloring")), 1
        )


if __name__ == "__main__":
    unittest.main()
