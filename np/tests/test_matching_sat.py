from itertools import permutations, product
import subprocess
import unittest
from unittest.mock import patch

from np.competitive_sat import solve
from np.families.all_different import matching
from np.model import CNF
from np.preprocessing.matching import _unsupported_edges, matching_lemmas
from np.tests.test_competitive_sat import rup
from np.tools.benchmark_matching import assignment_cnf


def check_rup(formula, proof):
    rows = list(formula.clauses)
    for clause in proof:
        if not rup(rows, clause):
            return False
        rows.append(clause)
    return True


class MatchingTests(unittest.TestCase):
    def test_alternating_supports_agree_with_permutations(self):
        layouts = tuple(permutations(range(4), 3))
        for domains in product(range(1, 16), repeat=3):
            candidates = tuple(p for p in layouts if all((1 << value) & d for value, d in zip(p, domains)))
            selected = matching(domains)
            if not candidates:
                self.assertIsNone(selected)
                continue
            self.assertIn(selected, candidates)
            unsupported = tuple(_unsupported_edges(domains, selected, 4))
            expected = {(i, col) for i, domain in enumerate(domains) for col in range(4)
                        if (1 << col) & domain and all(p[i] != col for p in candidates)}
            self.assertEqual({(i, col) for i, col, _ in unsupported}, expected)
            for row, column, hall in unsupported:
                self.assertNotIn(row, hall)
                neighbors = {v for i in hall for v in range(4) if v != column and (1 << v) & domains[i]}
                self.assertLess(len(neighbors), len(hall))

    def test_signed_permutation_and_model_preservation(self):
        unsigned = assignment_cnf(((0, 1), (0, 1), (0, 1, 2)))
        mapping = (-5, 2, -7, -1, 6, -4, 3)
        for instance, expected in (
            (unsigned, {(-5,), (-6,)}),
            (CNF(9, tuple(tuple(mapping[abs(lit) - 1] * (1 if lit > 0 else -1)
                                 for lit in reversed(row)) for row in reversed(unsigned.clauses))
                 + ((8, 9, -mapping[6]),)), {(-mapping[4],), (-mapping[5],)}),
        ):
            learned = matching_lemmas(instance)
            self.assertEqual((learned.rows, learned.columns), (3, 3))
            self.assertEqual(set(learned.solver_clauses), expected)
            self.assertTrue(check_rup(instance, learned.additions))
            stronger = CNF(instance.nvars, instance.clauses + learned.solver_clauses)
            for world in product((False, True), repeat=instance.nvars):
                self.assertEqual(stronger.accepts(world), instance.accepts(world))

    def test_missing_column_conflict_and_units(self):
        base = assignment_cnf(((0, 1), (0, 1), (0, 1, 2)))
        incomplete = CNF(base.nvars, tuple(row for row in base.clauses if row != (-1, -5)))
        learned = matching_lemmas(incomplete)
        self.assertNotIn((-5,), learned.solver_clauses)
        self.assertTrue(check_rup(incomplete, learned.additions))
        unit_conflict = CNF(base.nvars, base.clauses + ((-1,), (-2,)))
        root = matching_lemmas(unit_conflict)
        self.assertIn((), root.solver_clauses)
        self.assertTrue(check_rup(unit_conflict, root.additions))

    def test_hall_deficiency_and_proof_budget(self):
        formula = assignment_cnf(((0, 1),) * 3)
        learned = matching_lemmas(formula)
        self.assertEqual(learned.largest_hall, 3)
        self.assertIn((), learned.solver_clauses)
        self.assertTrue(check_rup(formula, learned.additions))
        limited = matching_lemmas(formula, max_steps=2)
        self.assertEqual(limited.largest_hall, 3)
        self.assertEqual(limited.additions, ())
        self.assertEqual(limited.skipped, 1)

    def test_certified_virtual_mutexes_in_sequential_encoding(self):
        formula = assignment_cnf((range(4),) * 4 + (range(5),), sequential=True)
        learned = matching_lemmas(formula, max_path_steps=20_000)
        self.assertEqual(set(learned.solver_clauses), {(-i,) for i in range(17, 21)})
        self.assertGreater(learned.path_mutexes, 0)
        self.assertTrue(check_rup(formula, learned.additions))
        self.assertTrue(check_rup(formula, matching_lemmas(formula, max_path_steps=1).additions))

    def test_solver_statistics_and_matching_report_are_independent(self):
        formula = assignment_cnf(((0, 1),) * 3)
        backend = subprocess.CompletedProcess([], 20, "s UNSATISFIABLE\nc conflicts: 0  0.00 per second\n", "")
        with patch("np.competitive_sat.subprocess.run", return_value=backend):
            answer = solve(formula, matching=True, collect_statistics=True)
        self.assertEqual(answer.conflicts, 0)
        self.assertIn((), answer.matching.solver_clauses)


if __name__ == "__main__":
    unittest.main()
