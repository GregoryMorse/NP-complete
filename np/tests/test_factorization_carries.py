from itertools import product
from math import isqrt
from random import Random
import unittest

from np.encodings.factorization import factorization_cnf
from np.factorization_carries import carry_possible, factor_bits, probe_carries
from np.factorization_frontier import prefix_units, viable_prefixes
from np.tools.benchmark_factorization_frontier import _synthetic_prime


def reference(number, left, right):
    carries = {0}
    columns = len(left) + len(right) - 1
    for index in range(columns):
        pairs = [(a, right[index - i]) for i, a in enumerate(left) if 0 <= index - i < len(right)]
        lower = sum(a is True and b is True for a, b in pairs)
        upper = sum(a is not False and b is not False for a, b in pairs)
        digit = (number >> index) & 1
        carries = {(carry + d) // 2 for carry in carries for d in range(lower, upper + 1)
                   if (carry + d) & 1 == digit}
    return number >> columns in carries


class CarryTests(unittest.TestCase):
    def test_masks_and_recurrence_against_explicit_carry_sets(self):
        for bits in product((False, True, None), repeat=5):
            left, right = bits[:2], bits[2:]
            for number in range(1 << len(bits)):
                self.assertEqual(carry_possible(number, left, right), reference(number, left, right))

    def test_probes_and_filter_preserve_all_small_factor_pairs(self):
        for a, b in product(range(8, 16), range(16, 32)):
            number = a * b
            domains = factor_bits(number, 4), factor_bits(number, 5)
            result = probe_carries(number, *domains, max_probes=9)
            self.assertTrue(result.feasible)
            for side, index, bit in result.fixed:
                self.assertEqual(bit, bool((a, b)[side] >> index & 1))
            if number & 1:
                for cut in range(5):
                    radix, states = viable_prefixes(number, 4, 5, cut, carry_filter=True)
                    self.assertIn((a % radix, b % radix), {(s.left_low, s.right_low) for s in states})

    def test_cut_filters_the_false_completion(self):
        radix, baseline = viable_prefixes(1353, 6, 6, 4)
        _, filtered = viable_prefixes(1353, 6, 6, 4, carry_filter=True)
        self.assertEqual(len(baseline), 3)
        self.assertEqual([(s.left_low, s.right_low) for s in filtered], [(1, 9), (9, 1)])
        self.assertEqual(set(prefix_units(radix, filtered, range(1, 5), range(7, 11)))
                         - set(prefix_units(radix, baseline, range(1, 5), range(7, 11))), {(-2,), (-8,)})
        plain, left, right = factorization_cnf(1353, 6, 6, encoding="carry-save", frontier_bits=4)
        stronger, a, b = factorization_cnf(1353, 6, 6, encoding="carry-save", frontier_bits=4,
                                           carry_filter=True)
        self.assertEqual((plain.nvars, left, right), (stronger.nvars, a, b))
        self.assertEqual(set(stronger.clauses) - set(plain.clauses), {(-2,), (-8,)})

    def test_boundaries_and_budget(self):
        self.assertTrue(carry_possible(0, (), (None,)))
        self.assertFalse(carry_possible(1, (), (None,)))
        self.assertFalse(carry_possible(4, (True,), (True,)))
        self.assertFalse(probe_carries(0, (True,), (True,)).feasible)
        self.assertEqual(probe_carries(7, (None,), (None, None, None), max_probes=0).probes, 0)
        with self.assertRaises(ValueError):
            carry_possible(-1, (), ())
        with self.assertRaises(ValueError):
            factor_bits(3, 1, (False,))

    def test_generated_small_primes(self):
        random = Random(5839)
        for width in (3, 12, 13, 20):
            prime = _synthetic_prime(width, random)
            self.assertEqual(prime.bit_length(), width)
            self.assertTrue(all(prime % divisor for divisor in range(2, isqrt(prime) + 1)))


if __name__ == "__main__":
    unittest.main()
