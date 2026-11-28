"""Independent counted boundaries for native functional cells and programs."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import unittest

from np.circuits import CircuitCNF
from np.model import CNF
from np.optimality.exact import verify_certificate
from np.testing.functional_blocks import programs, constraints, interpret, native

ROOT = Path(__file__).resolve().parents[1]


def models(f):
    return {w for w in product((False, True), repeat=f.nvars) if f.accepts(w)}


def holds(rows, values):
    return all(any(values[abs(v)-1] == (v > 0) for v in row) for row in rows)


class FunctionalBlockTests(unittest.TestCase):
    def test_all_signed_alias_half_cells_exact_and_strict_models(self):
        profiles = 0
        for n in (1, 2, 3):
            literals = tuple(range(1, n+1))+tuple(range(-n, 0))
            for a, b in product(literals, repeat=2):
                c = CircuitCNF(n, constant=False)
                s, t = c.half_adder(a, b)
                f = c.finish()
                self.assertEqual((s, t, f.nvars, len(f.clauses), f.size.literals), (n+1, n+2, n+2, 6, 16))
                images = set()
                for w in product((False, True), repeat=n):
                    image = c.evaluate(w)
                    total = sum(w[abs(v)-1] == (v > 0) for v in (a, b))
                    self.assertEqual(image, w+(bool(total % 2), bool(total // 2)))
                    images.add(image)
                self.assertEqual(models(f), images)
                strict = models(CNF(f.nvars+1, f.clauses))
                self.assertEqual(strict, {w+(tag,) for w in images for tag in (False, True)})
                self.assertEqual(Counter(w[:n] for w in strict), {w[:n]: 2 for w in images})
                self.assertGreater(len(strict), len(images))
                profiles += 1
        self.assertEqual(profiles, 56)

    def test_existing_constants_and_unused_source_coordinates_are_counted(self):
        for n in range(3):
            literals = tuple(range(1, n+2))+tuple(range(-(n+1), 0))
            for a, b in product(literals, repeat=2):
                c = CircuitCNF(n)
                s, t = c.half_adder(a, b)
                images = set()
                for w in product((False, True), repeat=n):
                    old = w+(False,)
                    total = sum(old[abs(v)-1] == (v > 0) for v in (a, b))
                    image = c.evaluate(w)
                    self.assertEqual(image, old+(bool(total % 2), bool(total // 2)))
                    self.assertEqual((image[s-1], image[t-1]), image[-2:])
                    images.add(image)
                self.assertEqual(models(c.finish()), images)
                self.assertEqual(len(images), 2**n)

    def test_coupled_program_source_constraints_and_final_assertions(self):
        positive = negative = strict_examples = 0
        for name, (n, ops) in programs().items():
            if name.startswith('half:'):
                continue
            base = native(n, ops)
            f = base.finish()
            reference = {w: interpret(w, ops) for w in product((False, True), repeat=n)}
            self.assertEqual({base.evaluate(w) for w in reference}, set(reference.values()))
            self.assertEqual(models(f), set(reference.values()))
            for mode in ('frame', 'assert'):
                for case, rows in constraints(n if mode == 'frame' else f.nvars).items():
                    expected = {image for w, image in reference.items()
                                if holds(rows, w if mode == 'frame' else image)}
                    c = native(n, ops, rows if mode == 'frame' else ())
                    if mode == 'assert':
                        for row in rows:
                            c.clause(row)
                    target = c.finish()
                    self.assertEqual(models(target), expected, (name, mode, case))
                    if expected:
                        positive += 1
                    else:
                        negative += 1
                    if case in ('empty', 'false'):
                        strict = models(CNF(target.nvars+1, target.clauses))
                        self.assertEqual(strict, {w+(tag,) for w in expected for tag in (False, True)})
                        if expected:
                            strict_examples += 1
                            self.assertGreater(len(strict), len(expected))
        self.assertGreater(positive, 50)
        self.assertGreater(negative, 20)
        self.assertGreater(strict_examples, 10)

    def test_invalid_references_are_atomic_and_wide_ids_keep_exact_costs(self):
        for n in (-1, True, 1.0, '2', None):
            with self.assertRaises(ValueError):
                CircuitCNF(n)
        c = CircuitCNF(2, constant=False)
        for a, b in ((0, 1), (1, 3), (True, 1), (1, False), (None, 1), (1, '2'), (1.0, 1)):
            with self.assertRaises(ValueError):
                c.half_adder(a, b)
            self.assertEqual((c.next_variable, c.clauses, c.gates), (3, [], []))
        n = 1 << 127
        large = CircuitCNF(n, constant=False)
        self.assertEqual(large.half_adder(n, -n), (n+1, n+2))
        f = large.finish()
        self.assertEqual((f.nvars, len(f.clauses), f.size.literals), (n+2, 6, 16))
        self.assertEqual(f.parameters['variable_id_bits'], 128)

    def test_count_division_does_not_replace_retained_output_semantics(self):
        c = CircuitCNF(2, constant=False)
        c.half_adder(1, 2)
        exact = c.finish()
        # Dropping both binary rows doubles every input fiber, but permits
        # wrong sum/carry values. It fails the retained four-port contract.
        damaged = CNF(4, exact.clauses[2:])
        bad_models = models(damaged)
        self.assertEqual(Counter(w[:2] for w in bad_models),
                         {w: 2 for w in product((False, True), repeat=2)})
        self.assertEqual(len(bad_models), 2*len(models(exact)))
        self.assertTrue(any(int(w[0])+int(w[1]) != int(w[2])+2*int(w[3]) for w in bad_models))
        fixed_boundary = ((-1,), (-2,), (-3,), (4,))
        self.assertFalse(models(CNF(4, exact.clauses+fixed_boundary)))
        self.assertTrue(models(CNF(4, damaged.clauses+fixed_boundary)))

    def test_saved_half_adder_exclusions_have_exact_scopes_and_replay(self):
        paths = sorted((ROOT/'results/optimality/circuits/half_adder').glob('*.json'))
        self.assertEqual(len(paths), 4)
        for path in paths:
            certificate = json.loads(path.read_text(encoding='utf-8'))
            verify_certificate(certificate)
            self.assertFalse(certificate['global_reduction_optimality'])
            spec = certificate['specification']
            self.assertEqual((spec['boundary'], spec['width']), (4, 3))
            self.assertEqual(spec['auxiliary'], int(spec['contract'] == 'uniform'))
            self.assertEqual(certificate['minimum_models_per_positive_fiber'], 1+spec['auxiliary'])


if __name__ == '__main__':
    unittest.main()
