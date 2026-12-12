from itertools import combinations, product
import unittest

from np.encodings.factorization import factorization_cnf
from np.factorization_carries import carry_possible
from np.factorization_windows import (
    _chain_totals, additional_window_clauses, factor_window_deductions, scan_column_pairs, window_deductions,
)
from np.model import CNF
from np.tools.benchmark_factorization_frontier import _opposite_deductions


def _bits(value, width):
    return tuple(bool(value >> i & 1) for i in range(width))


class CarryWindowTests(unittest.TestCase):
    def test_shared_path_rejects_independent_column_false_positive(self):
        left = right = (None,) * 3
        self.assertTrue(carry_possible(46, left, right))
        result = scan_column_pairs(46, left, right)
        self.assertFalse(result.feasible)
        self.assertEqual((result.examined, result.tightened, result.excluded_totals), (2, 1, 1))

    def test_path_weights_match_exhaustive_correlated_totals(self):
        for partial in product((None, False, True), repeat=5):
            worlds = tuple(_bits(a, 3) + _bits(b, 2) for a, b in product(range(8), range(4))
                           if all(bit is None or bit == value
                                  for bit, value in zip(partial, _bits(a, 3) + _bits(b, 2), strict=True)))
            for j in range(3):
                reachable = set()
                for world in worlds:
                    total = sum(1 << (i + k - j) for i, a in enumerate(world[:3])
                                for k, b in enumerate(world[3:]) if a and b and j <= i + k <= j + 1)
                    reachable.add(total)
                    number = sum(a * b * (1 << (i + k)) for i, a in enumerate(world[:3])
                                 for k, b in enumerate(world[3:]))
                    self.assertTrue(scan_column_pairs(number, partial[:3], partial[3:]).feasible)
                self.assertEqual(_chain_totals(partial[:3], partial[3:], j),
                                 sum(1 << value for value in reachable))

    def test_whole_product_windows_agree_with_exhaustive_projection(self):
        for number in range(64):
            witnesses = tuple(_bits(a, 3) + _bits(b, 3) for a, b in product(range(8), repeat=2)
                              if a * b == number)
            result = window_deductions(number, (None,) * 3, (None,) * 3, columns=5)
            if not witnesses:
                self.assertEqual(result.clauses, ((),))
                continue
            fixed = {i: witnesses[0][i] for i in range(6)
                     if all(witness[i] == witnesses[0][i] for witness in witnesses)}
            expected = {(i + 1 if value else -i - 1,) for i, value in fixed.items()}
            open_bits = tuple(i for i in range(6) if i not in fixed)
            for i, j in combinations(open_bits, 2):
                for x, y in product((False, True), repeat=2):
                    if not any(witness[i] == x and witness[j] == y for witness in witnesses):
                        expected.add((-i - 1 if x else i + 1, -j - 1 if y else j + 1))
            self.assertEqual(set(result.clauses), expected)

    def test_partial_overlapping_windows_preserve_known_assignments(self):
        for a, b in product(range(16), range(8)):
            model = _bits(a, 4) + _bits(b, 3)
            left = (model[0], None, model[2], None)
            right = (None, model[5], None)
            result = window_deductions(a * b, left, right, columns=3)
            self.assertTrue(CNF(7, result.clauses).accepts(model))

    def test_budget_and_factorization_integration(self):
        result = window_deductions(21, (None,) * 3, (None,) * 3, columns=2, max_assignments=0)
        self.assertEqual((result.clauses, result.examined_windows, result.checked_assignments), ((), 0, 0))
        result = factor_window_deductions(209, 4, 5, columns=4)
        plain, _, _ = factorization_cnf(209, 4, 5, encoding="carry-save")
        augmented, _, _ = factorization_cnf(209, 4, 5, encoding="carry-save", window_columns=4)
        self.assertTrue(result.clauses)
        self.assertEqual(augmented.nvars, plain.nvars)
        self.assertEqual(augmented.clauses, plain.clauses + result.clauses)
        selected, _, _ = factorization_cnf(209, 4, 5, encoding="carry-save", window_columns=4,
                                          window_only_stricter=True)
        clauses = additional_window_clauses(209, (4, 5), result.clauses)
        self.assertEqual(len(clauses), 7)
        self.assertEqual(selected.clauses, plain.clauses + clauses)

    def test_binary_certificate_query_negates_the_conjunction(self):
        base = CNF(3, ((1, 2),))
        deductions = ((1,), (-2, 3))
        contrary = _opposite_deductions(base, deductions)
        for world in product((False, True), repeat=3):
            possible = any(contrary.accepts(world + (flag,)) for flag in (False, True))
            self.assertEqual(possible, base.accepts(world) and not CNF(3, deductions).accepts(world))
