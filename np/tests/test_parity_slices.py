"""Complete small source/target counts for sum-only cells and suffix restriction."""
from collections import Counter
from itertools import product
import unittest
import json
from pathlib import Path

from np.circuits import CircuitCNF
from np.encodings.cnf_slices import restrict_prefix
from np.model import CNF
from np.solvers import models
from np.testing.parity_slices import sum_cases, slice_cases, native, source_truth, sum_truth, canonical, cell_parameters


class ParitySliceTests(unittest.TestCase):
    def test_pinned_inventory_examples_and_corruption_rejection(self):
        root = Path(__file__).resolve().parents[1]
        saved = json.loads((root/'fixtures/circuits/parity_slices.json').read_text(encoding='utf-8'))
        self.assertEqual(saved, dict(schema_version=1, sum_cases=sum_cases(), slice_cases=slice_cases()))
        from np.formal.check_parity_slices import check_profile, reject_corruptions, check_fixtures
        examples = json.loads((root/'formal/parity_examples.json').read_text(encoding='utf-8'))
        self.assertEqual(len(examples), 21)
        for row in examples:
            check_profile(row)
        self.assertEqual(reject_corruptions(examples), 165)
        with self.assertRaises(AssertionError):
            check_fixtures('\n'.join(json.dumps(row) for row in examples))

    def test_every_small_signed_cell_models_and_both_inverse_maps(self):
        positive = zero = 0
        for case in sum_cases():
            c, out = native(case)
            f = c.finish()
            size = cell_parameters(case)
            self.assertEqual((f.nvars, f.size.clauses, f.size.literals, f.parameters['k']),
                             tuple(size[key] for key in ('N', 'M', 'L', 'K')))
            images = set()
            for source in product((False, True), repeat=case['n']):
                image = c.evaluate(source)
                self.assertEqual(image[out-1], sum_truth(case, source))
                self.assertEqual(f.accepts(image), source_truth(case, source))
                self.assertEqual(image[:case['n']], source)
                if source_truth(case, source):
                    images.add(image)
            brute = {w for w in product((False, True), repeat=f.nvars) if f.accepts(w)}
            self.assertEqual(set(models(f)), brute)
            self.assertEqual(brute, images, case['id'])
            for target in brute:
                self.assertEqual(c.evaluate(target[:case['n']]), target)
            strict = CNF(f.nvars+1, f.clauses)
            doubled = set(models(strict))
            self.assertEqual(doubled, {w+(tag,) for w in brute for tag in (False, True)})
            self.assertEqual(len(doubled), 2*len(brute))
            positive += bool(brute)
            zero += not brute
        self.assertGreater(positive, 100)
        self.assertGreater(zero, 100)

    def test_complete_suffix_restriction_worlds_and_fibers(self):
        for case in slice_cases():
            f = CNF(case['n'], tuple(map(tuple, case['clauses'])))
            boundary = case['b']
            fibers = Counter(w[:boundary] for w in models(f))
            total = 0
            for tag in product((False, True), repeat=f.nvars-boundary):
                restricted = restrict_prefix(f, boundary, tag)
                for source in product((False, True), repeat=boundary):
                    self.assertEqual(restricted.accepts(source), f.accepts(source+tag), case['id'])
                total += len(tuple(models(restricted)))
            self.assertEqual(total, sum(fibers.values()))
            for source in product((False, True), repeat=boundary):
                direct = sum(f.accepts(source+tag) for tag in product((False, True), repeat=f.nvars-boundary))
                self.assertEqual(fibers[source], direct)

    def test_canonical_width_three_frontier_and_nonuniform_control(self):
        exact, strict = canonical(False), canonical(True)
        self.assertEqual((exact.nvars, exact.size.clauses, exact.size.literals, exact.parameters['k']), (5, 8, 24, 3))
        self.assertEqual((strict.nvars, strict.size.clauses, strict.size.literals), (6, 8, 24))
        for f, factor in ((exact, 1), (strict, 2)):
            fibers = Counter(w[:4] for w in models(f))
            self.assertEqual(sum(fibers.values()), 8*factor)
            for source in product((False, True), repeat=4):
                self.assertEqual(fibers[source], factor*int(sum(source) % 2 == 0))
        control = CNF(6, strict.clauses+((-1, 6),))
        fibers = Counter(w[:4] for w in models(control))
        self.assertEqual(sum(fibers.values()), 12)
        for source in product((False, True), repeat=4):
            self.assertEqual(fibers[source], (1 if source[0] else 2)*int(sum(source) % 2 == 0))

    def test_validation_is_atomic_and_restricts_declared_dimensions(self):
        for inputs in ((0, 1, 1), (1, True, 1), (1, 2, 99)):
            c = CircuitCNF(2)
            before = c.finish(), tuple(c.gates), c.next_variable
            with self.assertRaises(ValueError):
                c.sum_bit(*inputs)
            self.assertEqual((c.finish(), tuple(c.gates), c.next_variable), before)
        for boundary, tag in ((True, (False,)), (-1, ()), (3, ()), (1, ()), (1, (1,)), (0, (False,))):
            with self.assertRaises(ValueError):
                restrict_prefix(CNF(2, ()), boundary, tag)


if __name__ == '__main__':
    unittest.main()
