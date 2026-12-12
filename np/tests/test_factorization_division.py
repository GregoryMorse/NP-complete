from itertools import product
import unittest

from np.circuits import CircuitCNF
from np.encodings.division import constrain_exact_division
from np.encodings.factorization import factorization_cnf
from np.lab import models


def _word_value(witness, wires):
    return sum(int(witness[wire - 1]) << i for i, wire in enumerate(wires))


class ExactDivisionTests(unittest.TestCase):
    def test_every_small_target_and_ordered_factor_pair(self):
        for left_width, right_width in product(range(1, 4), repeat=2):
            pairs = tuple(product(range(1 << (left_width - 1), 1 << left_width),
                                  range(1 << (right_width - 1), 1 << right_width)))
            for number in range(1 << (left_width + right_width)):
                cnf, left, right = factorization_cnf(number, left_width, right_width, encoding="division")
                actual = sorted((_word_value(witness, left), _word_value(witness, right))
                                for witness in models(cnf))
                self.assertEqual(actual, [pair for pair in pairs if pair[0] * pair[1] == number],
                                 (number, left_width, right_width))

    def test_remainder_bounds_with_signed_and_zero_inputs(self):
        for number in range(32):
            circuit = CircuitCNF(5)
            constrain_exact_division(circuit, number, (-1, 2, 3), (4, 5))
            cnf = circuit.finish()
            for bits in product((False, True), repeat=5):
                left = int(not bits[0]) + 2 * int(bits[1]) + 4 * int(bits[2])
                right = int(bits[3]) + 2 * int(bits[4])
                self.assertEqual(cnf.accepts(circuit.evaluate(bits)), left * right == number)

    def test_composes_with_product_deductions(self):
        cnf, left, right = factorization_cnf(35, 3, 3, encoding="division", residue_bits=3,
                                            frontier_bits=2, carry_filter=True, carry_probes=8,
                                            window_columns=3, join_columns=3, join_assumptions=(2,))
        matches = sorted((_word_value(witness, left), _word_value(witness, right))
                         for witness in models(cnf))
        self.assertEqual(matches, [(5, 7), (7, 5)])


if __name__ == "__main__":
    unittest.main()
