"""Independent full small model sets and boundary tests for endpoint words."""
from itertools import product
import json
from pathlib import Path
import unittest

from np.circuits import CircuitCNF
from np.encodings.weighted_words import emit
from np.model import CNF
from np.solvers import models
from np.testing.word_programs import cases, native, oracle, parameters, result_value


class WordProgramTests(unittest.TestCase):
    def test_all_native_integer_results_model_sets_and_both_count_contracts(self):
        positive = zero = overflow = empty = 0
        for case in cases():
            c, ports = native(case)
            f = c.finish()
            size = parameters(case)
            self.assertEqual((f.nvars, f.size.clauses, f.size.literals, f.parameters['k']),
                             tuple(size[k] for k in ('N', 'M', 'L', 'K')), case['id'])
            expected = set()
            for source in product((False, True), repeat=case['n']):
                truth = oracle(case, source)
                image = c.evaluate(source)
                self.assertEqual(image[:case['n']], source)
                self.assertEqual(result_value(image, ports), truth['modular'])
                self.assertEqual(f.accepts(image), truth['accepted'])
                overflow += truth['total'] >= 2**case['width']
                if truth['accepted']:
                    expected.add(image)
            actual = set(models(f))
            self.assertEqual(actual, expected, case['id'])
            for target in actual:
                self.assertEqual(c.evaluate(target[:case['n']]), target)
            strict = CNF(f.nvars+1, f.clauses)
            tagged = set(models(strict))
            self.assertEqual(tagged, {w+(tag,) for w in actual for tag in (False, True)})
            positive += bool(actual)
            zero += not actual
            empty += case['width'] == 0
        self.assertTrue(positive and zero and overflow and empty)

    def test_reference_savings_and_independent_alias_constant_cases(self):
        improved = 0
        for case in cases():
            if not case['constant']:
                continue
            current, ports = native(case)
            reference, old_ports = native(case, reference=True)
            f, old = current.finish(), reference.finish()
            self.assertLessEqual(f.nvars, old.nvars)
            self.assertLessEqual(f.size.clauses, old.size.clauses)
            self.assertLessEqual(f.size.literals, old.size.literals)
            for source in product((False, True), repeat=case['n']):
                self.assertEqual(result_value(current.evaluate(source), ports),
                                 result_value(reference.evaluate(source), old_ports))
                self.assertEqual(f.accepts(current.evaluate(source)), old.accepts(reference.evaluate(source)))
            if case['kind'] == 'word':
                width = case['width']
                delta = (0, 0, 0) if width == 0 else (2, 6, 18) if width == 1 else (2, 6, 20)
                self.assertEqual((old.nvars-f.nvars, old.size.clauses-f.size.clauses, old.size.literals-f.size.literals), delta)
            improved += f.nvars < old.nvars
        self.assertGreater(improved, 100)

    def test_zero_and_one_bit_words_need_no_false_coordinate(self):
        c = CircuitCNF(0, constant=False)
        self.assertEqual(c.add_words_modular((), ()), ())
        self.assertEqual(list(models(c.finish())), [()])
        self.assertEqual(len(list(models(CNF(1, c.finish().clauses)))), 2)
        for a, b in product((1, -1), repeat=2):
            c = CircuitCNF(1, constant=False)
            output = c.add_words_modular((a,), (b,))
            self.assertEqual((c.finish().nvars, len(c.clauses), sum(map(len, c.clauses))), (2, 4, 12))
            for value in (False, True):
                image = c.evaluate((value,))
                self.assertEqual(image[output[0]-1], (value == (a > 0)) != (value == (b > 0)))

    def test_invalid_inputs_are_atomic_and_large_ids_do_not_enumerate_sources(self):
        c = CircuitCNF(2, constant=False)
        for left, right in (((1,), ()), ((0,), (1,)), ((True,), (1,)), ((1.0,), (1,)), ((1,), (3,)), ((1, 3), (1, 2))):
            before = c.next_variable, tuple(c.clauses), tuple(c.gates)
            with self.assertRaises(ValueError):
                c.add_words_modular(left, right)
            self.assertEqual((c.next_variable, tuple(c.clauses), tuple(c.gates)), before)
        c = CircuitCNF(1)
        for addition in ('unknown', None, True):
            before = c.next_variable, tuple(c.clauses), tuple(c.gates)
            with self.assertRaises(ValueError):
                emit(c, ((1, 2),), 2, addition=addition)
            self.assertEqual((c.next_variable, tuple(c.clauses), tuple(c.gates)), before)
        n = 2**128
        c = CircuitCNF(n, constant=False)
        c.add_words_modular((n, -1), (-n, 1))
        f = c.finish()
        self.assertEqual((f.nvars, f.size.clauses, f.size.literals), (n+4, 14, 40))
        self.assertEqual(f.parameters['variable_id_bits'], 129)

    def test_pinned_inventory_examples_and_corruption_guards(self):
        root = Path(__file__).resolve().parents[1]
        self.assertEqual(json.loads((root/'fixtures/circuits/word_programs.json').read_text(encoding='utf-8')),
                         dict(schema_version=1, cases=cases()))
        from np.formal.check_word_programs import check_profile, reject_corruptions
        examples = json.loads((root/'formal/word_program_examples.json').read_text(encoding='utf-8'))
        self.assertGreaterEqual(len(examples), 20)
        for row in examples:
            check_profile(row)
        self.assertGreater(reject_corruptions(examples), 100)


if __name__ == '__main__':
    unittest.main()
