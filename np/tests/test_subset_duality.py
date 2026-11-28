"""Complete small witnesses, signed bounds and scoped-optimality controls."""
from itertools import combinations, product
from math import comb
import unittest

from np.classic import KINDS, VertexSubset, brute_witnesses, count, signed_bits, subset_duality, subset_models
from np.graphs import Graph
from np.verify import audit_witnesses


class SubsetDualityTests(unittest.TestCase):
    def test_all_six_maps_on_all_1100_graphs_and_every_small_threshold(self):
        profiles = 0
        for n in range(6):
            pairs = tuple(combinations(range(n), 2))
            for mask in range(2**len(pairs)):
                g = Graph(n, tuple(e for i, e in enumerate(pairs) if mask & (1 << i)), False)
                for kind in KINDS:
                    for k in range(-1, n+2):
                        p = VertexSubset(g, k, kind)
                        original = set(brute_witnesses(p))
                        self.assertEqual(set(subset_models(p)), original)
                        for target in KINDS:
                            if target == kind:
                                continue
                            r = subset_duality(p, target_id=target)
                            transformed = set(brute_witnesses(r.target))
                            audit_witnesses(r, original, transformed)
                            flip = (kind == 'clique') != (target == 'clique')
                            negate = (kind == 'vertex-cover') != (target == 'vertex-cover')
                            self.assertEqual(r.target.graph.nvertices, n)
                            self.assertEqual(len(r.target.graph.edges), len(pairs)-len(g.edges) if flip else len(g.edges))
                            self.assertEqual(r.target.threshold, n-k if negate else k)
                            profiles += 1
        self.assertEqual(profiles, 6*sum(2**(n*(n-1)//2)*(n+3) for n in range(6)))

    def test_wide_signed_bounds_and_large_free_counts_without_enumeration(self):
        for n in (0, 1, 2, 3, 127, 128, 129, 255, 256, 257):
            g = Graph(n, (), False)
            for k in {-2**127-1, -1, 0, 1, n-1, n, n+1, 2**128}:
                for kind in KINDS:
                    p = VertexSubset(g, k, kind)
                    if kind == 'vertex-cover':
                        expected = 0 if k < 0 else 2**n if k >= n else sum(comb(n, j) for j in range(k+1))
                    elif kind == 'independent-set':
                        expected = 2**n if k <= 0 else 0 if k > n else sum(comb(n, j) for j in range(k, n+1))
                    else:
                        expected = n+1 if k <= 0 else n if k == 1 else 0
                    self.assertEqual(count(p), expected)
                    for target in KINDS:
                        if target == kind:
                            continue
                        r = subset_duality(p, target_id=target)
                        self.assertEqual(count(r.target), expected)
                        self.assertEqual(r.target.parameters['b_k'], signed_bits((r.target.threshold,)))
                        self.assertEqual(r.target.parameters['vertex_id_bits'], max(1, (n-1).bit_length()))
                        self.assertEqual(r.target.parameters['witness_bits'], n)
                        self.assertLessEqual(signed_bits((r.target.threshold,)), max(signed_bits((n,)), signed_bits((k,)))+1)

    def test_signed_field_minima_include_empty_lists_and_negative_powers(self):
        values = set(range(-257, 258)) | {sign*2**i+d for i in range(1, 129)
            for sign in (-1, 1) for d in (-1, 0, 1)}
        fields = [(), (0,), (-1,), (-1, 0), (-2**128, 2**127-1), (-2**128-1, 0)]
        fields += list(product(range(-2, 3), repeat=3))
        for zs in fields + [(z,) for z in values]:
            width = signed_bits(zs)
            self.assertGreaterEqual(width, 1)
            self.assertTrue(all(-2**(width-1) <= z < 2**(width-1) for z in zs))
            if width > 1:
                self.assertFalse(all(-2**(width-2) <= z < 2**(width-2) for z in zs))
        self.assertEqual([signed_bits((z,)) for z in (-129, -128, -1, 0, 127, 128)], [9, 8, 1, 1, 8, 9])
        self.assertEqual(signed_bits(()), 1)

    def test_graph_identification_needs_labelled_witnesses_and_loose_thresholds(self):
        left = Graph(3, ((0, 1),), False)
        right = Graph(3, ((0, 2),), False)
        for kind in KINDS:
            for k in range(-1, 5):
                a = set(brute_witnesses(VertexSubset(left, k, kind)))
                b = set(brute_witnesses(VertexSubset(right, k, kind)))
                self.assertEqual(len(a), len(b))
            loose = 3 if kind == 'vertex-cover' else 0
            self.assertNotEqual(set(brute_witnesses(VertexSubset(left, loose, kind))),
                set(brute_witnesses(VertexSubset(right, loose, kind))))
        empty = Graph(3, (), False)
        self.assertEqual(set(brute_witnesses(VertexSubset(empty, 3, 'clique'))),
            set(brute_witnesses(VertexSubset(left, 3, 'clique'))))
        # Clipping n-k at zero changes the empty-domain decision itself.
        p = VertexSubset(Graph(0, (), False), 1, 'independent-set')
        r = subset_duality(p, target_id='vertex-cover')
        self.assertEqual(r.target.threshold, -1)
        self.assertEqual((count(p), count(r.target)), (0, 0))
        self.assertEqual(count(VertexSubset(r.target.graph, 0, r.target.kind)), 1)


if __name__ == '__main__':
    unittest.main()
