"""Exact boundary compaction, independent counts and complete size vectors."""
from itertools import combinations
from unittest.mock import patch
import unittest

from np.classic import KINDS, VertexSubset, brute_witnesses, count, ilp_models, subset_to_ilp
from np.encodings.subset_policy import ilp_plan
from np.graphs import Graph
from np.verify import audit_witnesses


COSTS = ('n', 'm', 'nnz', 'b_A', 'b_rhs', 'integer_payload_bits', 'witness_bits')


class SubsetILPTests(unittest.TestCase):
    def test_all_small_graphs_signed_bounds_both_forms_and_full_inverse_maps(self):
        profiles = savings = 0
        for n in range(5):
            edges = tuple(combinations(range(n), 2))
            for mask in range(2**len(edges)):
                g = Graph(n, tuple(e for i, e in enumerate(edges) if mask & (1 << i)), False)
                for kind in KINDS:
                    for k in range(-2, n+3):
                        p = VertexSubset(g, k, kind)
                        original = tuple(brute_witnesses(p))
                        small, raw = (subset_to_ilp(p, compact=mode, encoding='identity') for mode in (True, False))
                        for r in (small, raw):
                            expected = set(brute_witnesses(r.target))
                            self.assertEqual(set(ilp_models(r.target)), expected)
                            self.assertEqual(count(r.target), len(expected))
                            audit_witnesses(r, original, expected)
                        a, b = small.target.parameters, raw.target.parameters
                        self.assertTrue(all(a[key] <= b[key] for key in COSTS))
                        savings += any(a[key] < b[key] for key in COSTS)
                        profiles += 1
        self.assertEqual(profiles, 3*sum(2**(n*(n-1)//2)*(n+5) for n in range(5)))
        self.assertGreater(savings, 0)

    def test_resolved_cases_skip_conflict_enumeration_and_lazy_source_reconstruction(self):
        cases = [
            VertexSubset(Graph(0, (), False), -1, 'vertex-cover'),
            VertexSubset(Graph(0, (), False), 1, 'independent-set'),
            VertexSubset(Graph(3, (), False), 0, 'vertex-cover'),
            VertexSubset(Graph(3, (), False), 3, 'independent-set'),
            VertexSubset(Graph(3, ((0, 1),), False), 0, 'vertex-cover'),
            VertexSubset(Graph(3, ((0, 1),), False), 3, 'independent-set'),
            VertexSubset(Graph(3, tuple(combinations(range(3), 2)), False), 3, 'clique'),
            VertexSubset(Graph(3, (), False), 3, 'clique'),
            VertexSubset(Graph(2**128, (), False), -1, 'vertex-cover'),
            VertexSubset(Graph(2**128, (), False), 2**128+1, 'independent-set'),
        ]
        for p in cases:
            with patch('np.transforms.subset_ilp.conflict_pairs', side_effect=AssertionError('expanded a resolved source')):
                r = subset_to_ilp(p)
            self.assertEqual(r.target.nvars, 0)
            self.assertEqual(r.target.coefficient_bits, 1)
            self.assertEqual(r.target.rhs_bits, 1)
            if p.graph.nvertices < 4:
                audit_witnesses(r, brute_witnesses(p), brute_witnesses(r.target))
            else:
                self.assertEqual(count(r.target), 0)
        # Even a declared huge unique universe must not be reconstructed until
        # decode is requested. This checks allocation, not a succinct verifier.
        p = VertexSubset(Graph(2**128, (), False), 0, 'vertex-cover')
        r = subset_to_ilp(p)
        self.assertEqual((r.target.nvars, len(r.target.rhs), count(r.target)), (0, 0, 1))

    def test_vacuous_bounds_remove_rhs_bits_and_preserve_large_free_counts(self):
        for n in (2, 3, 127, 128, 129, 255, 256, 257):
            for kind in ('vertex-cover', 'independent-set'):
                k = 2**128 if kind == 'vertex-cover' else -2**128
                p = VertexSubset(Graph(n, ((0, 1),), False), k, kind)
                compact, raw = (subset_to_ilp(p, compact=mode, encoding='identity') for mode in (True, False))
                self.assertEqual(count(compact.target), 3*2**(n-2))
                self.assertEqual(count(p), 3*2**(n-2))
                self.assertEqual((len(compact.target.rhs), compact.target.size.nonzeros), (1, 2))
                self.assertEqual(compact.target.rhs_bits, 1 if kind == 'vertex-cover' else 2)
                self.assertEqual(compact.target.coefficient_bits, 1 if kind == 'vertex-cover' else 2)
                self.assertLess(compact.target.parameters['integer_payload_bits'], raw.target.parameters['integer_payload_bits'])
        for n in (0, 1, 3, 128, 257):
            for kind, k in (('vertex-cover', n), ('independent-set', 0)):
                p = VertexSubset(Graph(n, (), False), k, kind)
                r = subset_to_ilp(p)
                self.assertEqual((r.target.nvars, r.target.matrix, r.target.rhs), (n, (), ()))
                self.assertEqual(count(r.target), 2**n)

    def test_compaction_is_exact_and_raw_reference_has_no_registry_variants(self):
        from np.registry import registry
        entries = [e for e in registry()['implementations'] if e['function'] == 'subset_to_ilp']
        self.assertEqual(len(entries), 6)
        self.assertTrue(all(e['counting'] == 'bijective' and e.get('options', {}).get('compact') is not False for e in entries))
        g = Graph(3, (), False)
        for mode in (None, 0, 1, 'raw'):
            with self.assertRaises(ValueError):
                subset_to_ilp(VertexSubset(g, 1, 'clique'), compact=mode)
        for args in ((-1, 0, 0, False), (1, 1, 0, False), (True, 0, 0, False), (2, 0, True, False)):
            with self.assertRaises(ValueError):
                ilp_plan(*args)
        # A nonvacuous row cannot be discarded: x<=0 has one model, while its
        # unconstrained Boolean universe has two.
        from np.classic import BinaryILP
        self.assertEqual(count(BinaryILP(1, ((1,),), (0,))), 1)
        self.assertEqual(count(BinaryILP(1, (), ())), 2)

    def test_constant_outputs_attain_positive_format_minima(self):
        true = subset_to_ilp(VertexSubset(Graph(3, (), False), 0, 'vertex-cover')).target
        false = subset_to_ilp(VertexSubset(Graph(3, ((0, 1),), False), 0, 'vertex-cover')).target
        self.assertEqual([true.parameters[k] for k in COSTS], [0, 0, 0, 1, 1, 0, 0])
        self.assertEqual([false.parameters[k] for k in COSTS], [0, 1, 0, 1, 1, 1, 0])
        self.assertEqual((count(true), count(false)), (1, 0))


if __name__ == '__main__':
    unittest.main()
