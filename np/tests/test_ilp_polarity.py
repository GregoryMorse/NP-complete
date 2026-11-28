"""Ordinary witness checks and complete finite variable-polarity frontiers."""
from itertools import combinations, product
from math import comb
import unittest

from np.classic import (BinaryILP, VertexSubset, brute_witnesses, conflict_pairs,
                       count, ilp_models, signed_bits, subset_to_ilp)
from np.encodings.ilp_polarity import complement_variables, flip_prefix
from np.graphs import Graph
from np.registry import build_reduction, registry
from np.verify import audit_witnesses


COSTS = ('n', 'm', 'nnz', 'b_A', 'b_rhs', 'integer_payload_bits', 'witness_bits')


def below(a, b):
    return all(a.parameters[key] <= b.parameters[key] for key in COSTS)


def field_frontier(points):
    points = set(points)
    return {p for p in points if not any(q != p and all(a <= b for a, b in zip(q, p)) for q in points)}


def xor(word, mask):
    return tuple(a != b for a, b in zip(word, mask))


class ILPPolarityTests(unittest.TestCase):
    def test_generic_small_signed_rows_all_masks_models_and_inverse_maps(self):
        problems = []
        for n in range(4):
            problems.extend(BinaryILP(n, (row,), (rhs,), signed_bits(row), signed_bits((rhs,)))
                            for row in product(range(-2, 3), repeat=n) for rhs in range(-3, 4))
            problems.append(BinaryILP(n, (), (), 8, 8))
        problems.extend([
            BinaryILP(2, ((1, 0), (1, 0)), (0, 0)),
            BinaryILP(2, ((1, 0), (-1, 0)), (0, -1)),
            BinaryILP(3, ((0, 0, 0),), (-1,)),
            BinaryILP(2, ((2**127, -2**126),), (2**125,), 129, 127),
        ])
        for p in problems:
            worlds = tuple(product((False, True), repeat=p.nvars))
            source = set(brute_witnesses(p))
            for mask in worlds:
                q = complement_variables(p, mask)
                target = set(brute_witnesses(q))
                self.assertEqual(set(ilp_models(q)), target)
                self.assertEqual({xor(w, mask) for w in source}, target)
                self.assertEqual(len(source), count(q))
                self.assertEqual((q.nvars, len(q.rhs), q.size.nonzeros),
                                 (p.nvars, len(p.rhs), p.size.nonzeros))
                for w in worlds:
                    self.assertEqual(p.accepts(w), q.accepts(xor(w, mask)))
                    self.assertEqual(xor(xor(w, mask), mask), w)

    def test_registered_forms_all_small_graphs_signed_bounds_and_complete_models(self):
        for n in range(5):
            pairs = tuple(combinations(range(n), 2))
            for mask in range(2**len(pairs)):
                g = Graph(n, tuple(e for j, e in enumerate(pairs) if mask >> j & 1), False)
                for kind in ('vertex-cover', 'independent-set', 'clique'):
                    for k in range(-2, n+3):
                        p = VertexSubset(g, k, kind)
                        source = set(brute_witnesses(p))
                        base = subset_to_ilp(p, encoding='identity').target
                        raw = subset_to_ilp(p, compact=False).target
                        forms = [build_reduction(prefix+kind, p) for prefix in ('V03-', 'V03U-')]
                        for r in forms:
                            target = set(brute_witnesses(r.target))
                            self.assertEqual(set(ilp_models(r.target)), target)
                            self.assertEqual(count(r.target), len(source))
                            audit_witnesses(r, source, target)
                        self.assertLessEqual(forms[0].target.parameters['integer_payload_bits'],
                                             base.parameters['integer_payload_bits'])
                        self.assertTrue(any(below(r.target, base) for r in forms))
                        self.assertTrue(any(below(r.target, raw) for r in forms))

    def test_complete_conflict_free_mask_field_frontiers(self):
        for n in range(2, 9):
            for kind in ('vertex-cover', 'independent-set'):
                for k in range(1, n):
                    p = VertexSubset(Graph(n, (), False), k, kind)
                    base = subset_to_ilp(p, encoding='identity').target
                    points = []
                    for mask in product((False, True), repeat=n):
                        q = complement_variables(base, mask)
                        points.append((q.coefficient_bits, q.rhs_bits))
                    forms = [subset_to_ilp(p, encoding=mode).target for mode in ('payload', 'unit-rhs')]
                    candidates = {(q.coefficient_bits, q.rhs_bits) for q in forms}
                    self.assertEqual(candidates, field_frontier(points))
                    gap = n-k if kind == 'vertex-cover' else k
                    self.assertEqual(candidates, {(1, signed_bits((-gap,))), (1 if gap == 1 else 2, 1)})
                    if gap == 1:
                        self.assertEqual(forms[0], forms[1])
                    else:
                        self.assertLess(forms[0].parameters['integer_payload_bits'],
                                        forms[1].parameters['integer_payload_bits'])
                        self.assertFalse(below(forms[0], forms[1]))
                        self.assertFalse(below(forms[1], forms[0]))

    def test_every_mask_conflict_field_optima_and_prefix_counterexamples(self):
        for n in range(2, 5):
            pairs = tuple(combinations(range(n), 2))
            worlds = tuple(product((False, True), repeat=n))
            for code in range(2**len(pairs)):
                g = Graph(n, tuple(e for j, e in enumerate(pairs) if code >> j & 1), False)
                for kind in ('vertex-cover', 'independent-set', 'clique'):
                    for k in range(1, n):
                        p = VertexSubset(g, k, kind)
                        edges = conflict_pairs(p)
                        if not edges:
                            continue
                        base = subset_to_ilp(p, encoding='identity').target
                        targets = [complement_variables(base, mask) for mask in worlds]
                        self.assertEqual({q.coefficient_bits for q in targets}, {2})
                        minimum = min(q.rhs_bits for q in targets)
                        graph_witness = any(sum(mask) == k and all(
                            not(mask[a] and mask[b]) if kind == 'vertex-cover' else mask[a] or mask[b]
                            for a, b in edges) for mask in worlds)
                        self.assertEqual(minimum, 1 if graph_witness else 2)
                        constructed = subset_to_ilp(p).target
                        self.assertLessEqual(constructed.rhs_bits, 2)
                        best = next(q for q in targets if q.rhs_bits == minimum)
                        self.assertTrue(all(below(best, q) for q in targets))
                        if not graph_witness:
                            self.assertTrue(all(below(constructed, q) for q in targets))
        # A polynomial prefix choice need not find an existing one-bit mask.
        for p, better in [
            (VertexSubset(Graph(3, ((0, 1),), False), 2, 'vertex-cover'), (True, False, True)),
            (VertexSubset(Graph(3, ((0, 1), (1, 2)), False), 1, 'independent-set'), (False, True, False)),
        ]:
            base = subset_to_ilp(p, encoding='identity').target
            self.assertEqual(subset_to_ilp(p, mask_strategy='prefix').target.rhs_bits, 2)
            self.assertEqual(subset_to_ilp(p).target.rhs_bits, 1)
            self.assertEqual(complement_variables(base, better).rhs_bits, 1)

    def test_large_counts_wide_bounds_and_positive_field_tradeoffs(self):
        for n in (3, 31, 64, 129, 257):
            for kind in ('vertex-cover', 'independent-set'):
                k = 2**128 if kind == 'vertex-cover' else -2**128
                p = VertexSubset(Graph(n, ((0, 1),), False), k, kind)
                for mode in ('payload', 'unit-rhs'):
                    r = subset_to_ilp(p, encoding=mode)
                    self.assertEqual((r.target.coefficient_bits, r.target.rhs_bits), (1, 1))
                    self.assertEqual(count(r.target), 3*2**(n-2))
        for n in (3, 5, 31, 64, 129):
            for k in {1, n//2, n-1}:
                for kind in ('vertex-cover', 'independent-set'):
                    p = VertexSubset(Graph(n, (), False), k, kind)
                    expected = sum(comb(n, i) for i in (range(k+1) if kind == 'vertex-cover' else range(k, n+1)))
                    for mode in ('payload', 'unit-rhs'):
                        r = subset_to_ilp(p, encoding=mode)
                        self.assertEqual(count(r.target), expected)
        for kind, edges, k in [
            ('vertex-cover', (), 1), ('independent-set', (), 4),
            ('clique', tuple(combinations(range(5), 2)), 4),
        ]:
            p = VertexSubset(Graph(5, edges, False), k, kind)
            a, b = (subset_to_ilp(p, encoding=mode) for mode in ('payload', 'unit-rhs'))
            self.assertEqual((count(a.target), count(b.target)), (6, 6))
            self.assertEqual((a.target.coefficient_bits, a.target.rhs_bits), (1, 3))
            self.assertEqual((b.target.coefficient_bits, b.target.rhs_bits), (2, 1))
            self.assertEqual((a.target.parameters['integer_payload_bits'], b.target.parameters['integer_payload_bits']), (8, 11))

    def test_shape_statistics_are_needed_even_with_equal_n_m_k_and_counts(self):
        a = VertexSubset(Graph(3, ((0, 1),), False), 2, 'vertex-cover')
        b = VertexSubset(Graph(3, ((0, 2),), False), 2, 'vertex-cover')
        self.assertEqual(a.parameters, b.parameters)
        x, y = (subset_to_ilp(p, mask_strategy='prefix').target for p in (a,b))
        self.assertEqual((count(x), count(y)), (5, 5))
        self.assertEqual((x.rhs_bits, y.rhs_bits), (2, 1))
        self.assertEqual((x.parameters['integer_payload_bits'], y.parameters['integer_payload_bits']), (16, 14))

    def test_invalid_options_masks_and_literal_reference(self):
        p = VertexSubset(Graph(3, ((0, 1),), False), 1, 'vertex-cover')
        for mode in (None, False, 1, 'best', 'balanced'):
            with self.assertRaises(ValueError):
                subset_to_ilp(p, encoding=mode)
        raw = [subset_to_ilp(p, compact=False, encoding=mode).target for mode in ('payload', 'unit-rhs', 'identity')]
        self.assertTrue(all(q == raw[0] for q in raw))
        for mask in ((), (True,), (True, 0, False), (True, False, False, False)):
            with self.assertRaises(ValueError):
                complement_variables(raw[0], mask)
        for size in (-1, True, 4):
            with self.assertRaises(ValueError):
                flip_prefix((True, False, True), size)
        for size in range(4):
            w = (True, False, True)
            self.assertEqual(flip_prefix(flip_prefix(w, size), size), w)
        entries = [e for e in registry()['implementations'] if e['function'] == 'subset_to_ilp']
        self.assertEqual(len(entries), 6)
        self.assertEqual({e['options']['encoding'] for e in entries}, {'payload', 'unit-rhs'})
        self.assertTrue(all(e['counting'] == 'bijective' for e in entries))


if __name__ == '__main__':
    unittest.main()
