"""Boundary value analysis (BVA), distinct from bounded variable addition."""

import itertools
import unittest

from np import CNF, cnf_to_3cnf, count_models, identity, models, solve, threecnf_to_cnf
from np.oracles import brute_models
from np.verify import audit


class CompleteThreeVariableBoundaries(unittest.TestCase):
    def check(self, problem, expected_count=None):
        expected = set(brute_models(problem))
        actual = list(models(problem))
        self.assertEqual(set(actual), expected)
        self.assertEqual(len(actual), len(expected))
        self.assertEqual(count_models(problem), len(expected))
        if expected_count is not None:
            self.assertEqual(len(expected), expected_count)
        witness = solve(problem)
        self.assertEqual(witness is not None, bool(expected))
        for reduction in (identity(problem), identity(problem, problem_id="3sat"),
                          threecnf_to_cnf(problem), cnf_to_3cnf(problem)):
            audit(reduction)

    def test_all_256_subsets_of_eight_full_width_clauses(self):
        clauses = tuple(tuple(sign * (i + 1) for i, sign in enumerate(signs))
                        for signs in itertools.product((-1, 1), repeat=3))
        for mask in range(256):
            selected = tuple(c for i, c in enumerate(clauses) if mask & (1 << i))
            # Each distinct full-width clause excludes exactly one distinct assignment.
            self.check(CNF(3, selected), 8 - len(selected))
            self.check(CNF(4, selected), 2 * (8 - len(selected)))
            self.check(CNF(3, selected + ((),)), 0)

    def test_all_3304_normalized_three_variable_formulas_with_at_most_three_clauses(self):
        clauses = tuple(tuple(sign * (i + 1) for i, sign in enumerate(signs) if sign)
                        for signs in itertools.product((-1, 0, 1), repeat=3))
        total = 0
        for width in range(4):
            for selected in itertools.combinations(clauses, width):
                self.check(CNF(3, selected))
                total += 1
        self.assertEqual(total, 3304)

    def test_count_unsafe_preprocessing_counterexamples(self):
        # Pure assignment and autarky deletion lose nonuniform extension information.
        original = CNF(2, ((1, 2),))
        self.assertEqual(count_models(original), 3)
        self.assertEqual(count_models(CNF(1, ())), 2)  # After existentially eliminating x.
        self.assertEqual(count_models(CNF(2, ())), 4)  # Dropping the touched clause alone.
        self.assertEqual(count_models(CNF(2, ((1,),))), 2)  # Fixing pure/autarky x=True.
        # Common one-direction bounded variable addition has a 2-element fiber.
        original = CNF(3, ((1, 2), (1, 3)))
        bva = CNF(4, ((1, 4), (-4, 2), (-4, 3)))
        full_definition = CNF(4, bva.clauses + ((4, -2, -3),))
        self.assertEqual(count_models(original), 5)
        self.assertEqual(count_models(bva), 6)
        self.assertEqual(count_models(full_definition), 5)


if __name__ == "__main__":
    unittest.main()
