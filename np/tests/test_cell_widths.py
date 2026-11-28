import json
import unittest
from collections import Counter
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'formal'))
from check_cell_widths import check_examples
from np.model import CNF
from np.solvers import models
from np.testing.cell_widths import (BOUNDARY, LAYOUTS, bits, cell, cell_image, code, codec_cases,
    holds, normalized_formula, relation, transport_cases, transport_shape)


class CellWidthTests(unittest.TestCase):
    def test_saved_typed_inverse_examples_and_all_corruption_guards(self):
        examples = json.loads((ROOT/'formal/cell_width_examples.json').read_text(encoding='utf-8'))
        rejected = check_examples(examples)
        self.assertEqual(len(rejected), 45)
        self.assertEqual(len(set(rejected)), 45)
        self.assertIn('wrong-retained-full-adder-port', rejected)
        self.assertIn('wrong-actual-boundary-fiber', rejected)
        self.assertIn('omitted-padding-tag', rejected)
        self.assertIn('missing-zero-dimensional-witness', rejected)

    def test_native_and_catalogue_cells_all_boundary_fibers_and_same_source_division(self):
        total_worlds = total_models = invalid = 0
        for kind, layout in LAYOUTS:
            counts = []
            for division in (False, True):
                spec = cell(kind, layout, division)
                complete = {w for w in (bits(spec['n'], u) for u in range(2**spec['n'])) if holds(spec['rows'], w)}
                self.assertEqual(set(models(CNF(spec['n'], spec['rows']))), complete)
                fibers = Counter(tuple(w[i] for i in spec['ports']) for w in complete)
                for u in range(2**BOUNDARY[kind]):
                    source = bits(BOUNDARY[kind], u)
                    valid = relation(kind, source)
                    self.assertEqual(fibers[source], spec['factor'] if valid else 0)
                    invalid += not valid
                    if valid:
                        for tag in ((False, True) if division else (None,)):
                            image = cell_image(kind, layout, source, tag)
                            self.assertIn(image, complete)
                            self.assertEqual(tuple(image[i] for i in spec['ports']), source)
                self.assertEqual(max(map(len, spec['rows'])), 3)
                counts.append(len(complete))
                total_worlds += 2**spec['n']
                total_models += len(complete)
            self.assertGreater(counts[0], 0)
            self.assertEqual(counts[1], 2*counts[0])
        self.assertEqual((total_worlds, total_models, invalid), (552, 108, 168))
        # q=0 counts can all vanish despite a positive boundary relation.
        self.assertTrue(relation('half', (False,)*4))
        self.assertEqual(list(models(CNF(4, ((),)))), [])

    def test_all_522_normalized_formulas_complete_transport_models_and_aliased_ports(self):
        native = {}
        for n in range(3):
            for mask in range(2**(3**n)):
                rows = normalized_formula(n, mask)
                native[n, mask] = {w for w in models(CNF(n, rows))}
                self.assertEqual(native[n, mask], {bits(n, u) for u in range(2**n) if holds(rows, bits(n, u))})
        count = images = boundary_profiles = zero = 0
        for c in transport_cases():
            _, rows, ports, permutation = transport_shape(c)
            original = native[c['n'], c['mask']]
            old_fibers = Counter(tuple(w[i] for i in c['ports']) for w in original)
            wanted = set()
            for w in original:
                renamed = [False]*c['n']
                for i, b in enumerate(w):
                    renamed[permutation[i]] = b
                for tag in ((False, True) if c['division'] else (None,)):
                    wanted.add(tuple(renamed) + (() if tag is None else (tag,)))
            actual = set(models(CNF(c['n']+int(c['division']), rows)))
            self.assertEqual(actual, wanted)
            fibers = Counter(tuple(w[i] for i in ports) for w in actual)
            for u in range(2**len(ports)):
                b = bits(len(ports), u)
                self.assertEqual(fibers[b], old_fibers[b]*(2 if c['division'] else 1))
                boundary_profiles += 1
            count += 1
            images += len(actual)
            zero += c['n'] == 0
        self.assertEqual((len(native), count, images, boundary_profiles, zero), (522, 6200, 2346, 18552, 8))

    def test_codec_inventory_power_boundaries_and_wide_samples_without_world_enumeration(self):
        counts = Counter()
        widths = set()
        for kind, b, h, u in codec_cases():
            selected = bits(b+h, u)[:b]
            self.assertEqual(code(selected), u % 2**b)
            if kind in ('half', 'full'):
                self.assertEqual(relation(kind, selected), relation(kind, bits(b, u % 2**b)))
            if kind == 'wide':
                widths.add(b)
            counts[kind] += 1
        self.assertEqual(counts, dict(prefix=1905, wide=80, half=1008, full=992))
        self.assertEqual(widths, {0, 1, 3, 64, 128, 129})
