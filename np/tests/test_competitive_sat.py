import io
from itertools import combinations, product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from np.circuits import CircuitCNF
from np.component_counting import count_component_models
from np.competitive_sat import _read_result, read_dimacs, solve, write_dimacs
from np.encodings.factorization import factorization_cnf, low_product_clauses
from np.encodings.multiplication import emit_product
from np.model import CNF
from np.preprocessing.arithmetic import arithmetic_lemmas
from np.preprocessing.lookahead import lookahead_lemmas
from np.solvers import count_models


def rup(rows, candidate):
    assigned = {-lit for lit in candidate}
    while True:
        units = set()
        for row in rows:
            if assigned.intersection(row):
                continue
            remaining = {lit for lit in row if -lit not in assigned}
            if not remaining:
                return True
            if len(remaining) == 1:
                units.update(remaining)
        if any(-unit in units for unit in units):
            return True
        if units <= assigned:
            return False
        assigned.update(units)


def adder():
    c = CircuitCNF(3)
    outputs = c.full_adder(1, 2, 3)
    return c.finish(), outputs


class ArithmeticTests(unittest.TestCase):
    def check_lemmas(self, formula, result):
        rows = list(formula.clauses)
        for lemma in result.additions:
            self.assertTrue(rup(rows, lemma), lemma)
            rows.append(lemma)
        enhanced = CNF(formula.nvars, tuple(rows))
        for model in product((False, True), repeat=formula.nvars):
            self.assertEqual(enhanced.accepts(model), formula.accepts(model))

    def test_full_adder_and_signed_relabeling(self):
        formula, outputs = adder()
        learned = arithmetic_lemmas(formula)
        self.assertEqual(learned.full_adders, 1)
        self.assertEqual(len(learned.consequences), 6)
        for literal in (1, 2, 3):
            self.assertIn((-literal, *outputs), learned.consequences)
            self.assertIn((literal, *(-value for value in outputs)), learned.consequences)
        self.check_lemmas(formula, learned)
        rename = (0, -4, 1, -7, 3, -6, 2, -5)
        signed = CNF(formula.nvars, tuple(
            tuple(rename[abs(lit)] if lit > 0 else -rename[abs(lit)] for lit in reversed(row))
            for row in reversed(formula.clauses)
        ))
        self.assertEqual(arithmetic_lemmas(signed).full_adders, 1)
        self.check_lemmas(signed, arithmetic_lemmas(signed))

    def test_incomplete_adder_is_not_bound(self):
        formula, _ = adder()
        incomplete = CNF(formula.nvars, formula.clauses[:-1])
        self.assertEqual(arithmetic_lemmas(incomplete).full_adders, 0)

    def test_busy_wire_does_not_exhaust_compact_adder_budget(self):
        formula, _ = adder()
        distractors = tuple(row for low in range(8, 46, 2)
                            for row in ((1, low, low + 1), (1, -low, -low - 1), (-1, low, -low - 1)))
        busy = CNF(45, formula.clauses + distractors)
        learned = arithmetic_lemmas(busy, max_candidates=8)
        self.assertEqual(learned.full_adders, 1)
        self.assertEqual(len(learned.solver_clauses), 6)

    def test_majority_adders_with_flat_and_chained_parity(self):
        def parity(*ports):
            return tuple(tuple(bit * var for bit, var in zip(signs, ports))
                         for signs in product((-1, 1), repeat=len(ports)) if signs.count(-1) % 2)

        majority = tuple(row for a, b in combinations((1, 2, 3), 2)
                         for row in ((-a, -b, 5), (a, b, -5)))
        for nvars, sum_rows in ((5, parity(1, 2, 3, 4)), (6, parity(1, 2, 6) + parity(3, 4, 6))):
            with self.subTest(nvars=nvars):
                formula = CNF(nvars, sum_rows + majority)
                learned = arithmetic_lemmas(formula)
                self.assertEqual(learned.full_adders, 1)
                self.assertEqual(len(learned.solver_clauses), 6)
                self.check_lemmas(formula, learned)

    def test_xor_elimination_and_limits(self):
        circuit = CircuitCNF(2, constant=False)
        first = circuit.xor_gate(1, 2)
        second = circuit.xor_gate(1, -2)
        formula = circuit.finish()
        learned = arithmetic_lemmas(formula)
        self.assertEqual(learned.xor_relations, 2)
        self.assertEqual(learned.parity_links, 1)
        self.assertEqual(set(learned.consequences), {(first, second), (-first, -second)})
        self.check_lemmas(formula, learned)
        self.assertFalse(arithmetic_lemmas(formula, max_added=1).additions)
        self.assertFalse(arithmetic_lemmas(formula, max_candidates=0).additions)

    def test_all_eight_ternaries_prove_contradiction(self):
        rows = tuple(product((1, -1), (2, -2), (3, -3)))
        formula = CNF(3, rows)
        learned = arithmetic_lemmas(formula)
        self.assertIn((), learned.solver_clauses)
        self.check_lemmas(formula, learned)
        self.assertNotIn((), arithmetic_lemmas(CNF(3, rows[:-1])).solver_clauses)

    def test_unsigned_multipliers_against_integer_products(self):
        for first_width, second_width in ((0, 2), (2, 3), (5, 3), (5, 5)):
            circuit = CircuitCNF(first_width + second_width)
            left = range(1, first_width + 1)
            right = range(first_width + 1, first_width + second_width + 1)
            outputs = [emit_product(circuit, left, right, encoding=mode)
                       for mode in ("schoolbook", "karatsuba", "carry-save")]
            for a, b in product(range(1 << first_width), range(1 << second_width)):
                inputs = tuple(bool(word & (1 << bit))
                               for word, width in ((a, first_width), (b, second_width))
                               for bit in range(width))
                values = circuit.evaluate(inputs)
                for bits in outputs:
                    number = sum(int(values[abs(lit) - 1] == (lit > 0)) << i
                                 for i, lit in enumerate(bits))
                    self.assertEqual(number, a * b)

    def test_gaussian_elimination_combines_three_rows(self):
        def xor(ports, parity):
            return tuple(
                tuple(-var if bit else var for var, bit in zip(ports, values))
                for values in product((0, 1), repeat=len(ports)) if sum(values) % 2 != parity
            )

        rows = xor((1, 2, 3), 0) + xor((1, 2, 4), 0) + xor((3, 4, 5), 1)
        for suffix, target in (((), (5,)), (((-5,),), ())):
            formula = CNF(5, rows + suffix)
            learned = arithmetic_lemmas(formula, local=False, gaussian=True)
            self.assertGreaterEqual(learned.gaussian_rows, 2)
            self.assertIn(target, learned.solver_clauses)
            self.check_lemmas(formula, learned)
        self.assertFalse(arithmetic_lemmas(CNF(5, rows), local=False, gaussian=True, max_added=1).additions)

    def test_low_product_constraints_exhaustively(self):
        for width in range(5):
            modulus = 1 << width
            left = range(1, width + 1)
            right = range(width + 1, width * 2 + 1)
            for target in range(modulus):
                formula = CNF(width * 2, tuple(low_product_clauses(target, left, right)))
                for a, b in product(range(modulus), repeat=2):
                    model = tuple(bool(word >> i & 1) for word in (a, b) for i in range(width))
                    self.assertEqual(formula.accepts(model), (a * b - target) % modulus == 0)

    def test_factorization_operands_and_boundaries(self):
        base, left, right = factorization_cnf(21, 2, 3, encoding="carry-save")
        strengthened, other_left, other_right = factorization_cnf(21, 2, 3, encoding="carry-save", residue_bits=2)
        self.assertEqual((left, right), ((1, 2), (3, 4, 5)))
        self.assertEqual((left, right), (other_left, other_right))
        self.assertEqual(base.nvars, strengthened.nvars)
        self.assertEqual(strengthened.clauses[:len(base.clauses)], base.clauses)
        for number, a, b, residue in ((-1, 1, 1, 0), (4, 1, 1, 0), (0, 0, 1, 0), (1, 2, 3, 3)):
            with self.assertRaises(ValueError):
                factorization_cnf(number, a, b, residue_bits=residue)


class LookaheadTests(unittest.TestCase):
    def check_proofs(self, formula, learned):
        rows = list(formula.clauses)
        for row in learned:
            self.assertTrue(rup(rows, row), row)
            rows.append(row)
        enhanced = CNF(formula.nvars, tuple(rows))
        for model in product((False, True), repeat=formula.nvars):
            self.assertEqual(formula.accepts(model), enhanced.accepts(model))

    def test_two_branches_discover_necessary_assignment(self):
        formula = CNF(6, ((-1, 2), (-1, 3), (-2, -3, 6), (1, 4), (1, 5), (-4, -5, 6)))
        self.assertFalse(rup(formula.clauses, (6,)))
        learned = lookahead_lemmas(formula, max_variables=1)
        self.assertEqual(learned, ((-1, 6), (1, 6), (6,)))
        self.check_proofs(formula, learned)
        self.assertEqual(lookahead_lemmas(formula, max_work=1), ())

    def test_double_lookahead_explains_both_secondary_conflicts(self):
        formula = CNF(4, ((-1, 2, 3), (-1, 2, -3), (-1, -2, 4), (-1, -2, -4)))
        self.assertEqual(lookahead_lemmas(formula, max_variables=1), ())
        learned = lookahead_lemmas(formula, depth=2, max_variables=1)
        self.assertEqual(learned, ((-1, -2), (-1, 2), (-1,)))
        self.check_proofs(formula, learned)


class ComponentCountingTests(unittest.TestCase):
    def test_components_after_propagation_and_free_variables(self):
        formula = CNF(8, ((1,), (-1, 2, 3), (-1, 4, 5), (6, 7)))
        self.assertEqual(count_component_models(formula), 54)
        self.assertEqual(count_models(formula), 54)
        large = CNF(150, tuple((i, i + 1) for i in range(1, 121, 2)))
        self.assertEqual(count_component_models(large), 3**60 * 2**30)


class CDCLTests(unittest.TestCase):
    def test_dimacs_uses_declared_universe_and_clause_boundaries(self):
        formula = read_dimacs(io.StringIO("c example\np cnf 9 3\n1\nc split\n-2 0 0\n3 0\n%\n0\n"))
        self.assertEqual(formula, CNF(9, ((1, -2), (), (3,))))
        out = io.StringIO()
        write_dimacs(out, formula)
        self.assertEqual(read_dimacs(io.StringIO(out.getvalue())), formula)
        for invalid in ("1 0", "p cnf 1 1\n1", "p cnf 1 1\n2 0", "p cnf 1 0\n0"):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                read_dimacs(io.StringIO(invalid))

    def test_backend_model_is_checked_against_original(self):
        formula = CNF(2, ((1,),))
        self.assertEqual(_read_result(formula, "s SATISFIABLE\nv 1 0\n", 10),
                         ("SATISFIABLE", (True, False)))
        for wrong in ("s SATISFIABLE\nv -1 0\n", "s SATISFIABLE\nv 1 -1 0\n",
                      "s SATISFIABLE\nv 1 0 -2\n", "s UNSATISFIABLE\n"):
            with self.subTest(wrong=wrong), self.assertRaises(RuntimeError):
                _read_result(formula, wrong, 10)

    def test_proof_prefix_replays_against_original(self):
        base, (sum_bit, carry) = adder()
        formula = CNF(base.nvars, base.clauses + ((1,), (-sum_bit,), (-carry,)))

        def backend(command, **kwargs):
            self.assertIn("--no-binary", command)
            with Path(command[-2]).open(encoding="ascii") as stream:
                strengthened = read_dimacs(stream)
            self.assertEqual(strengthened.clauses[:len(formula.clauses)], formula.clauses)
            self.assertGreater(len(strengthened.clauses), len(formula.clauses))
            self.assertTrue(rup(strengthened.clauses, ()))
            Path(command[-1]).write_bytes(b"0\n")
            return subprocess.CompletedProcess(command, 20, "s UNSATISFIABLE\n", "")

        with TemporaryDirectory() as directory:
            proof = Path(directory) / "answer.drat"
            with patch("np.competitive_sat.subprocess.run", side_effect=backend):
                result = solve(formula, arithmetic=True, proof_path=proof)
            self.assertEqual(result.status, "UNSATISFIABLE")
            rows = list(formula.clauses)
            lines = proof.read_text(encoding="ascii").splitlines()
            self.assertTrue(any(line.startswith("d ") for line in lines))
            for line in lines[:-1]:
                if line.startswith("d "):
                    rows.remove(tuple(map(int, line.split()[1:-1])))
                    continue
                lemma = tuple(map(int, line.split()[:-1]))
                self.assertTrue(rup(rows, lemma), lemma)
                rows.append(lemma)
            self.assertEqual(tuple(rows), formula.clauses + result.arithmetic.solver_clauses)
            self.assertEqual(lines[-1], "0")
            self.assertTrue(rup(rows, ()))

    def test_timeout_does_not_publish_proof(self):
        formula = CNF(1, ((1,),))
        with TemporaryDirectory() as directory:
            proof = Path(directory) / "answer.drat"
            with patch("np.competitive_sat.subprocess.run", side_effect=subprocess.TimeoutExpired("cdcl", 1)):
                self.assertEqual(solve(formula, timeout=1, proof_path=proof).status, "UNKNOWN")
            self.assertFalse(proof.exists())

    def test_input_empty_clause_gets_a_checkable_proof(self):
        formula = CNF(0, ((),))
        with TemporaryDirectory() as directory:
            proof = Path(directory) / "empty.drat"
            backend = subprocess.CompletedProcess([], 20, "s UNSATISFIABLE\n", "")
            with patch("np.competitive_sat.subprocess.run", return_value=backend):
                self.assertEqual(solve(formula, proof_path=proof).status, "UNSATISFIABLE")
            self.assertEqual(proof.read_bytes(), b"0\n")
