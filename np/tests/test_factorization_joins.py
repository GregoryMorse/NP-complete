from itertools import product
import unittest

from np.encodings.factorization import factorization_cnf
from np.factorization_joins import _project_carries, factor_join_deductions, join_deductions
from np.factorization_windows import _chain_totals, window_totals
from np.model import CNF


def _worlds(word):
    return product(*[(False, True) if bit is None else (bit,) for bit in word])


def _value(word):
    return sum(int(bit) << i for i, bit in enumerate(word))


class WindowJoinTests(unittest.TestCase):
    def test_split_exposes_a_joint_blocker(self):
        result = factor_join_deductions(65, 3, 4, columns=4)
        self.assertEqual(result.joint_blockers, 1)
        self.assertEqual(result.removed_carries, 2)
        self.assertIn((-2, -5), result.clauses)

    def test_assumed_branch_keeps_both_factor_orders(self):
        guarded = factor_join_deductions(35, 3, 3, columns=4, assumptions=(2,))
        self.assertIn((-2, -5), guarded.clauses)
        formula = CNF(6, guarded.clauses)
        for a, b in ((5, 7), (7, 5)):
            self.assertTrue(formula.accepts(tuple(bool(value >> i & 1) for value in (a, b) for i in range(3))))
        self.assertEqual(factor_join_deductions(35, 3, 3, columns=4, assumptions=(-1,)).clauses, ((1,),))
        self.assertEqual(factor_join_deductions(35, 3, 3, columns=4, assumptions=(2, -2)).clauses, ())
        with self.assertRaises(ValueError):
            factor_join_deductions(35, 3, 3, columns=4, assumptions=(7,))
        plain, _, _ = factorization_cnf(35, 3, 3, encoding="carry-save")
        enhanced, _, _ = factorization_cnf(35, 3, 3, encoding="carry-save", join_columns=4, join_assumptions=(2,))
        self.assertEqual(enhanced.clauses, plain.clauses + guarded.clauses)

    def test_weighted_totals_match_full_enumeration(self):
        for bits in product((False, True, None), repeat=5):
            left, right = bits[:3], bits[3:]
            worlds = list(product(_worlds(left), _worlds(right)))
            for width in range(1, 5):
                for start in range(5 - width):
                    totals = {sum(1 << (i + j - start) for i, x in enumerate(a) for j, y in enumerate(b)
                                  if x and y and start <= i + j < start + width)
                              for a, b in worlds}
                    actual = window_totals(left, right, start, width)
                    self.assertEqual(actual, sum(1 << total for total in totals))
                    if width == 2:
                        self.assertEqual(actual, _chain_totals(left, right, start))

    def test_carry_projections_match_literal_equation(self):
        totals = {0, 1, 4, 8, 17}
        allowed = {0, 2, 3, 4}
        for radix in (2, 4, 16):
            for digit in range(radix):
                for incoming in (False, True):
                    supported = {carry for carry in allowed if any(
                        (carry + d == radix * outer + digit if incoming else
                         outer + d == radix * carry + digit)
                        for d, outer in product(totals, range(1, 4)))}
                    self.assertEqual(
                        _project_carries(sum(1 << d for d in totals), radix, digit, (1, 3),
                                         sum(1 << c for c in allowed), incoming=incoming),
                        sum(1 << c for c in supported),
                    )

    def test_join_preserves_every_small_completion(self):
        for left, right in (
            ((None,) * 3, (None,) * 3),
            ((True, None, False, None), (True, None, None)),
            ((None, True), (None, None, True)),
        ):
            worlds = list(product(_worlds(left), _worlds(right)))
            for number in range(1 << (len(left) + len(right))):
                result = join_deductions(number, left, right, columns=3)
                formula = CNF(len(left) + len(right), result.clauses)
                for a, b in worlds:
                    if _value(a) * _value(b) == number:
                        self.assertTrue(formula.accepts(a + b), (number, a, b, result))

    def test_budgets_and_boundaries(self):
        partial = (True, None, True)
        result = join_deductions(35, partial, partial, max_projections=2)
        self.assertEqual((result.boundaries, result.projections, result.refinements), (1, 2, 0))
        self.assertEqual(join_deductions(35, partial, partial, max_boundaries=0).projections, 0)
        self.assertEqual(join_deductions(1, (), partial).clauses, ((),))
        with self.assertRaises(ValueError):
            window_totals(partial, partial, 3, 3)
        with self.assertRaises(ValueError):
            join_deductions(35, partial, partial, columns=9)
