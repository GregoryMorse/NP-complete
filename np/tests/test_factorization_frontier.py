from collections import defaultdict
from itertools import product
import unittest

from np.circuits import CircuitCNF
from np.encodings.factorization import factorization_cnf
from np.encodings.multiplication import emit_product
from np.encodings.ntt import MAX_NTT_LENGTH, emit_ntt_coefficients
from np.factorization_frontier import measure_cut, prefix_units, viable_prefixes


def bits(number, width):
    return tuple(bool(number >> i & 1) for i in range(width))


def value(assignment, word):
    return sum(1 << i for i, lit in enumerate(word) if assignment[abs(lit) - 1] == (lit > 0))


class NTTTests(unittest.TestCase):
    def test_raw_coefficients_against_direct_convolution(self):
        for m, n in ((1, 1), (2, 2), (2, 3), (3, 4)):
            circuit = CircuitCNF(m + n)
            columns = emit_ntt_coefficients(circuit, range(1, m + 1), range(m + 1, m + n + 1))
            formula = circuit.finish()
            for a, b in product(range(1 << m), range(1 << n)):
                left, right = bits(a, m), bits(b, n)
                expected = [0] * (m + n - 1)
                for i, x in enumerate(left):
                    for j, y in enumerate(right):
                        expected[i + j] += x and y
                assignment = circuit.evaluate(left + right)
                self.assertEqual([value(assignment, word) for word in columns], expected)
                self.assertTrue(formula.accepts(assignment))

    def test_exact_carried_product_across_512_inputs(self):
        circuit = CircuitCNF(9)
        word = emit_product(circuit, range(1, 5), range(5, 10), encoding="ntt")
        for a, b in product(range(16), range(32)):
            self.assertEqual(value(circuit.evaluate(bits(a, 4) + bits(b, 5)), word), a * b)

    def test_empty_operand_and_transform_size_limit(self):
        circuit = CircuitCNF(2)
        zero = emit_product(circuit, (), (1, -2), encoding="ntt")
        self.assertEqual(zero, (circuit.false, circuit.false))
        self.assertEqual(emit_product(circuit, (), (), encoding="ntt"), ())
        over = CircuitCNF(MAX_NTT_LENGTH + 2)
        with self.assertRaisesRegex(ValueError, "point limit"):
            emit_product(over, (1,), range(2, MAX_NTT_LENGTH + 3), encoding="ntt")


class FrontierTests(unittest.TestCase):
    def test_exact_frontiers_and_units_against_brute_force(self):
        m, n = 3, 4
        left, right = tuple(range(1, m + 1)), tuple(range(m + 1, m + n + 1))
        all_pairs = tuple(product(range(1 << (m - 1), 1 << m), range(1 << (n - 1), 1 << n)))
        for number, cut in product(range(1, 1 << (m + n), 2), range(m + 1)):
            radix, states = viable_prefixes(number, m, n, cut)
            units = prefix_units(radix, states, left[:cut], right[:cut])
            expected = defaultdict(list)
            for a, b in all_pairs:
                if a * b == number:
                    expected[a % radix, b % radix].append((a // radix, b // radix))
                    assignment = bits(a, m) + bits(b, n)
                    for row in units:
                        self.assertTrue(any(assignment[abs(lit) - 1] == (lit > 0) for lit in row))
            measurement = measure_cut(number, m, n, cut)
            self.assertEqual(measurement["live_prefixes"], len(expected))
            self.assertEqual(measurement["distinct_nonempty_suffix_sets"],
                             len({tuple(sorted(pairs)) for pairs in expected.values()}))

    def test_quotient_bucket_merges_inequivalent_states(self):
        measurement = measure_cut(1353, 6, 6, 4)
        witness = measurement["unsafe_quotient_merge"]
        self.assertEqual(measurement["interval_survivors"], 3)
        self.assertEqual(measurement["operand_swap_classes"], 2)
        self.assertEqual(witness["quotient"], 84)
        self.assertEqual(witness["prefixes"], ((1, 9), (3, 3)))
        self.assertEqual(witness["suffix_sets"], (((2, 2),), ()))

    def test_shared_units_append_to_each_encoding(self):
        expected = ((1,), (-3,), (5,), (-7,))
        for encoding in ("carry-save", "karatsuba", "ntt"):
            baseline, *wires = factorization_cnf(209, 4, 5, encoding=encoding)
            stronger, *other_wires = factorization_cnf(209, 4, 5, encoding=encoding, frontier_bits=3)
            self.assertEqual(baseline.nvars, stronger.nvars)
            self.assertEqual(wires, other_wires)
            self.assertEqual(stronger.clauses, baseline.clauses + expected)

    def test_budget_leaves_exact_counts_unknown(self):
        measurement = measure_cut(209, 4, 5, 3, max_trials=1)
        self.assertEqual(measurement["oracle_trials"], 2)
        self.assertIsNone(measurement["live_prefixes"])
        with self.assertRaisesRegex(ValueError, "prefix budget"):
            viable_prefixes(209, 4, 5, 3, max_prefixes=3)


if __name__ == "__main__":
    unittest.main()
