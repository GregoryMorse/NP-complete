import ast
import itertools
import json
import random
import unittest
import warnings
from dataclasses import replace
from pathlib import Path

from np import CNF, CNFSize, cnf_to_3cnf, count_models, identity, models, solve, threecnf_to_cnf
from np.oracles import all_normalized_cnfs, brute_count, brute_models
from np.verify import audit
from np.registry import catalog, matrix, registry


class ModelTests(unittest.TestCase):
    def test_declared_universe_and_empty_semantics(self):
        self.assertEqual(count_models(CNF(0, ())), 1)
        self.assertEqual(solve(CNF(0, ())), ())
        self.assertEqual(count_models(CNF(0, ((),))), 0)
        self.assertIsNone(solve(CNF(0, ((),))))
        self.assertEqual(count_models(CNF(8, ())), 256)
        self.assertEqual(count_models(CNF(8, ((8,),))), 128)

    def test_validation_and_immutability(self):
        for nvars, clauses in ((-1, ()), (True, ()), (1, ((0,),)), (1, ((2,),)), (1, ((True,),))):
            with self.assertRaises(ValueError):
                CNF(nvars, clauses)
        clauses = [[1]]
        problem = CNF.from_clauses(clauses, nvars=2)
        clauses[0].append(-1)
        self.assertEqual(problem.clauses, ((1,),))
        self.assertFalse(problem.accepts((True,)))
        self.assertFalse(problem.accepts((1, 0)))
        with self.assertRaises(ValueError):
            threecnf_to_cnf(CNF(4, ((1, 2, 3, 4),)))


class SolverTests(unittest.TestCase):
    def assert_solver(self, problem):
        expected = set(brute_models(problem))
        actual = list(models(problem))
        self.assertEqual(set(actual), expected, problem)
        self.assertEqual(len(actual), len(expected), "duplicate witnesses")
        self.assertEqual(count_models(problem), len(expected), problem)
        witness = solve(problem)
        self.assertEqual(witness is not None, bool(expected), problem)
        if witness is not None:
            self.assertTrue(problem.accepts(witness))

    def test_all_522_normalized_formulas_through_two_variables(self):
        total = 0
        for nvars in range(3):
            for problem in all_normalized_cnfs(nvars):
                self.assert_solver(problem)
                total += 1
        self.assertEqual(total, 522)

    def test_raw_ordered_formulas_including_tautologies_and_repetitions(self):
        clauses = [c for width in range(3) for c in itertools.product((-2, -1, 1, 2), repeat=width)]
        # Every ordered pair from the 21 raw clauses of width 0..2.
        for pair in itertools.product(clauses, repeat=2):
            self.assert_solver(CNF(2, pair))

    def test_seeded_larger_formulas(self):
        rng = random.Random(20261027)
        for _ in range(200):
            nvars = rng.randrange(1, 9)
            clauses = tuple(tuple(rng.choice((-1, 1)) * rng.randrange(1, nvars + 1)
                                  for _ in range(rng.randrange(0, 7)))
                            for _ in range(rng.randrange(0, 12)))
            self.assert_solver(CNF(nvars, clauses))

    def test_canonical_example_fixture_counts(self):
        path = Path(__file__).resolve().parents[1] / "examples" / "sat.json"
        for example in json.loads(path.read_text(encoding="utf-8")):
            problem = CNF(example["nvars"], example["clauses"])
            self.assertEqual(brute_count(problem), example["count"], example["id"])
            self.assertEqual(count_models(problem), example["count"], example["id"])

    def test_metamorphic_relabel_reorder_duplicate_tautology_and_free_variable(self):
        problem = CNF(3, ((1, -2), (2, 3), (-1, -3)))
        original_count = brute_count(problem)
        permutation = {1: 3, 2: 1, 3: 2}
        relabeled = CNF(3, tuple(tuple(permutation[abs(lit)] * (1 if lit > 0 else -1)
                                      for lit in clause) for clause in problem.clauses))
        variants = (relabeled, CNF(3, tuple(reversed(problem.clauses))),
                    CNF(3, problem.clauses * 2), CNF(3, problem.clauses + ((1, -1),)))
        for variant in variants:
            self.assertEqual(count_models(variant), original_count)
        self.assertEqual(count_models(CNF(4, problem.clauses)), 2 * original_count)


class ReductionTests(unittest.TestCase):
    def test_entire_two_by_two_square_on_all_small_normalized_instances(self):
        for nvars in range(3):
            for problem in all_normalized_cnfs(nvars):
                for reduction in (identity(problem), identity(problem, problem_id="3sat"),
                                  cnf_to_3cnf(problem), threecnf_to_cnf(problem)):
                    audit(reduction)

    def test_all_1365_raw_single_clauses_through_width_five(self):
        total = 0
        for width in range(6):
            for clause in itertools.product((-2, -1, 1, 2), repeat=width):
                problem = CNF(2, (clause,))
                for parsimonious in (False, True):
                    reduction = cnf_to_3cnf(problem, parsimonious=parsimonious)
                    self.assertTrue(reduction.target.is_3cnf)
                    audit(reduction)
                    self.assertEqual(count_models(reduction.target), brute_count(reduction.target))
                total += 1
        self.assertEqual(total, 1365)

    def test_shared_variable_clauses_and_longer_chains(self):
        examples = (
            CNF(6, ((1, 2, 3, 4, 5, 6), (-1, -2, -3, -4, -5, -6))),
            CNF(5, ((1, -1, 2, 2, -3, 4, 5), (1,), (-5,))),
            CNF(8, ((8, 8, 8, 8),)),
            CNF(0, ()), CNF(0, ((),)),
        )
        for problem in examples:
            original = problem.clauses
            for parsimonious in (False, True):
                reduction = cnf_to_3cnf(problem, parsimonious=parsimonious)
                audit(reduction)
                self.assertEqual(count_models(reduction.target), brute_count(reduction.target))
            self.assertEqual(problem.clauses, original)

    def test_120_seeded_interacting_long_clause_instances(self):
        rng = random.Random(2402)
        for _ in range(120):
            nvars = rng.randrange(1, 6)
            clauses = tuple(tuple(rng.choice((-1, 1)) * rng.randrange(1, nvars + 1)
                                  for _ in range(rng.randrange(0, 7)))
                            for _ in range(rng.randrange(1, 4)))
            problem = CNF(nvars, clauses)
            for parsimonious in (False, True):
                reduction = cnf_to_3cnf(problem, parsimonious=parsimonious)
                audit(reduction)
                self.assertEqual(count_models(reduction.target), brute_count(reduction.target))

    def test_nonparsimonious_counterexample_and_per_witness_fibers(self):
        problem = CNF(4, ((1, 2, 3, 4),))
        decision = audit(cnf_to_3cnf(problem, parsimonious=False))
        parsimonious = audit(cnf_to_3cnf(problem))
        self.assertEqual((decision.source_count, decision.target_count), (15, 24))
        self.assertEqual((decision.minimum_fiber, decision.maximum_fiber), (1, 2))
        self.assertEqual((parsimonious.source_count, parsimonious.target_count), (15, 15))
        self.assertEqual((parsimonious.minimum_fiber, parsimonious.maximum_fiber), (1, 1))

    def test_exact_raw_size_formulas(self):
        problem = CNF(6, ((1, 2, 3, 4), (1, 2, 3, 4, 5, 6), (), (1, 1)))
        # S=1+3=4; original size=(6,4,12).
        self.assertEqual(cnf_to_3cnf(problem).target.size, CNFSize(10, 16, 36))
        self.assertEqual(cnf_to_3cnf(problem, parsimonious=False).target.size, CNFSize(10, 8, 20))

    def test_invalid_witnesses_and_audit_cap(self):
        reduction = cnf_to_3cnf(CNF(4, ((1, 2, 3, 4),)))
        with self.assertRaises(ValueError):
            reduction.decode((False,) * reduction.target.nvars)
        with self.assertRaises(ValueError):
            reduction.encode((False,) * 4)
        with self.assertRaises(ValueError):
            audit(reduction, max_variables=4)

    def test_auditor_rejects_false_contracts_size_maps_and_decoders(self):
        problem = CNF(4, ((1, 2, 3, 4),))
        decision = cnf_to_3cnf(problem, parsimonious=False)
        with self.assertRaises(AssertionError):
            audit(replace(decision, counting="bijective"))
        bijection = cnf_to_3cnf(problem)
        with self.assertRaises(AssertionError):
            audit(replace(bijection, predicted_size=problem.size))
        with self.assertRaises(AssertionError):
            audit(replace(bijection, decode=lambda _: (True, True, True, True)))

    def test_legacy_transform_without_executing_module_experiments(self):
        # Extract only these reviewed definitions. Importing sat.py would run
        # smallest_counter_example() and test_sat() at module level.
        legacy_path = Path(__file__).resolve().parents[2] / "sat.py"
        with warnings.catch_warnings():
            warnings.filterwarnings("ignore", category=SyntaxWarning, message=".*invalid escape.*")
            tree = ast.parse(legacy_path.read_text(encoding="utf-8"))
        selected = [node for node in tree.body if isinstance(node, ast.FunctionDef)
                    and node.name in ("sat_to_tsat_clauses", "check_sat")]
        self.assertEqual(len(selected), 2)
        namespace = {}
        exec(compile(ast.Module(body=selected, type_ignores=[]), str(legacy_path), "exec"), namespace)
        legacy = namespace["sat_to_tsat_clauses"]
        for width in range(4, 8):
            problem = CNF(width, (tuple(range(1, width + 1)),))
            for parsimonious in (False, True):
                clauses, _, _ = legacy(problem.clauses, parsimonius=parsimonious)
                target = CNF(max(abs(lit) for c in clauses for lit in c), clauses)
                new = cnf_to_3cnf(problem, parsimonious=parsimonious)
                self.assertEqual(target.size, new.target.size)
                self.assertEqual(brute_count(target), brute_count(new.target))
        with self.assertRaises(ValueError):
            legacy(())  # Existing max(empty-set) issue; keep the regression visible.
        self.assertIsNone(legacy(((), (1,))))  # Existing inconsistent return shape.


class RegistryTests(unittest.TestCase):
    def test_ranked_catalog_and_growing_matrix_coverage(self):
        entries = catalog()
        self.assertEqual(len(entries), 100)
        self.assertEqual([entry["id"] for entry in entries[:3]],
                         ["sat", "3sat", "directed-hamiltonian-cycle"])
        square = matrix(2)
        self.assertEqual(square["ordered_cells"], 4)
        self.assertEqual(square["tested_direct_cells"], 4)
        self.assertTrue(all(cell["bijective_tested"] for cell in square["cells"]))
        self.assertEqual(matrix(3)["tested_direct_cells"], 9)
        self.assertEqual(matrix(4)["tested_direct_cells"], 16)
        self.assertTrue(all(cell["bijective_tested"] for cell in matrix(4)["cells"]))
        self.assertFalse(square["optimality_audit_complete"])
        for invalid in (0, 101):
            with self.assertRaises(ValueError):
                matrix(invalid)
        known_ids = {entry["id"] for entry in entries}|{entry['id'] for entry in registry().get('explicit_variant_nodes',[])}
        for implementation in registry()["implementations"]:
            self.assertIn(implementation["source"], known_ids)
            self.assertIn(implementation["target"], known_ids)


if __name__ == "__main__":
    unittest.main()
