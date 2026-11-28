"""Complete small fiber counts, inverse maps and boundary sums for seeded rows."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import unittest

from np.circuits import CircuitCNF
from np.encodings.weighted_words import emit
from np.model import CNF
from np.solvers import models
from np.testing.seeded_rows import cases, native, value, parameters


class SeededRowsTests(unittest.TestCase):
    def test_pinned_inventory_and_cross_language_corruption_guards(self):
        root = Path(__file__).resolve().parents[1]
        inventory = json.loads((root/'fixtures/circuits/seeded_rows.json').read_text(encoding='utf-8'))
        self.assertEqual(inventory, dict(schema_version=1, cases=cases()))
        from np.formal.check_seeded_rows import check_profile, reject_corruptions, strict_equal
        examples = json.loads((root/'formal/seeded_row_examples.json').read_text(encoding='utf-8'))
        self.assertEqual(len(examples), 6)
        for row in examples:
            check_profile(row)
        self.assertGreaterEqual(reject_corruptions(examples), 50)
        with self.assertRaises(AssertionError):
            strict_equal({'integer': True}, {'integer': 1})

    def test_complete_small_rows_integer_oracle_counts_and_inverse_maps(self):
        positive = negative = overflowing = 0
        for case in cases():
            if case['label'] == 'wide-word-and-overflow':
                continue
            c, word = native(case)
            f = c.finish()
            size = parameters(case)
            self.assertEqual((f.nvars, f.size.clauses, f.size.literals, f.parameters['k']),
                             tuple(size[key] for key in ('N', 'M', 'L', 'K')))
            images = set()
            for bits in product((False, True), repeat=case['n']):
                total = value(case, bits)
                modular = total % 2**case['width']
                overflowing += total >= 2**case['width']
                target = c.evaluate(bits)
                computed = sum(2**i for i, literal in enumerate(word) if target[abs(literal)-1] == (literal > 0))
                self.assertEqual(computed, modular)
                self.assertEqual(f.accepts(target), modular <= case['bound'])
                self.assertEqual(target[:case['n']], bits)
                if modular <= case['bound']:
                    images.add(target)
            actual = set(models(f))
            self.assertEqual(actual, images, case['id'])
            fibers = Counter(w[:case['n']] for w in actual)
            for bits in product((False, True), repeat=case['n']):
                self.assertEqual(fibers[bits], int(value(case, bits) % 2**case['width'] <= case['bound']))
            for target in actual:
                self.assertEqual(c.evaluate(target[:case['n']]), target)
            if f.nvars <= 9:
                self.assertEqual(actual, {w for w in product((False, True), repeat=f.nvars) if f.accepts(w)})
            strict = set(models(CNF(f.nvars+1, f.clauses)))
            self.assertEqual(strict, {w+(tag,) for w in images for tag in (False, True)})
            self.assertEqual(len(strict), 2*len(actual))
            positive += bool(actual)
            negative += not actual
        self.assertGreater(positive, 100)
        self.assertGreater(negative, 10)
        self.assertGreater(overflowing, 100)

    def test_exact_savings_against_reference_and_wide_integer_semantics(self):
        savings = 0
        for case in cases():
            if case['label'] == 'complete-small-modular' and case['width'] > 1:
                continue
            c, word = native(case)
            old, old_word = native(case, reference=True)
            f, previous = c.finish(), old.finish()
            width = case['width'] if case['terms'] else 0
            self.assertEqual((previous.nvars-f.nvars, previous.size.clauses-f.size.clauses,
                              previous.size.literals-f.size.literals), (3*width, 10*width, 30*width))
            savings += width > 0
            size = parameters(case)
            self.assertEqual((f.nvars, f.size.clauses, f.size.literals, f.parameters['k']),
                             tuple(size[key] for key in ('N', 'M', 'L', 'K')))
            for bits in product((False, True), repeat=case['n']):
                actual, reference = c.evaluate(bits), old.evaluate(bits)
                def read(ports, assignment):
                    return sum(2**i for i, literal in enumerate(ports) if assignment[abs(literal)-1] == (literal > 0))
                self.assertEqual(read(word, actual), read(old_word, reference))
                self.assertEqual(f.accepts(actual), previous.accepts(reference))
                if sum(coefficient for _, coefficient in case['terms']) < 2**case['width']:
                    self.assertEqual(f.accepts(actual), value(case, bits) <= case['bound'])
        self.assertGreater(savings, 100)

    def test_input_validation_is_atomic(self):
        for terms, width in (([(True, 1)], 1), ([(0, 1)], 1), ([(4, 1)], 1),
                             ([(1, True)], 1), ([(1, -1)], 1), ([(1, 1, 1)], 1),
                             ([(1, 1), (99, 2)], 2), ([], -1), ([], True)):
            c = CircuitCNF(1)
            before = c.finish(), tuple(c.gates), c.next_variable
            with self.assertRaises(ValueError):
                emit(c, terms, width)
            self.assertEqual((c.finish(), tuple(c.gates), c.next_variable), before)
        with self.assertRaises(ValueError):
            emit(CircuitCNF(1, constant=False), [(1, 1)], 1)


if __name__ == '__main__':
    unittest.main()
