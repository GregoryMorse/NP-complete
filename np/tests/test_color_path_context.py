"""Keep raw permutation counts distinct from pinned and normalized witnesses."""

from itertools import product
import unittest
from unittest.mock import patch

from np.model import CNF
from np.optimality.proof_reuse import current_focused_receipt, color_path_components
from np.registry import registry
from np.research.color_path import routes, verify
from np.routing import build_path, route_registry
from np.tests.test_color_path import inventory, sources


class ColorPathContextTests(unittest.TestCase):
    def test_all_ternary_subsets(self):
        # Each signed clause rules out a different one of the eight words.
        clauses = tuple(product((1, -1), (2, -2), (3, -3)))
        cases = [(t, 'exact', 1) for t in (routes.PRE, routes.LISTS, *routes.NORMALIZED)]
        cases += [(t, 'strict_division', 3) for t in (routes.PRE, routes.LISTS)]
        cases += [(t, 'strict_division', 6) for t in routes.RAW]
        checked = words = 0
        for mask in range(1 << len(clauses)):
            p = CNF(3, tuple(c for i, c in enumerate(clauses) if mask >> i & 1))
            xs = sources(p)
            self.assertEqual(len(xs), 8 - mask.bit_count())
            for target, mode, factor in cases:
                with self.subTest(mask=mask, target=target, mode=mode):
                    r = routes.build(p, target, contract=mode)
                    words += len(inventory(r, xs, factor))
                    checked += 1
        self.assertEqual((checked, words), (2048, 22528))

    def test_composed_words(self):
        catalogue = route_registry()
        data = registry()
        rows = [*routes.consumers(data, catalogue), *routes.raw_consumers(data, catalogue)]
        groups = [row for row in rows if row['source'] == 'sat']
        self.assertEqual({row['target'] for row in groups}, {routes.PRE, routes.LISTS, *routes.RAW})
        p = CNF(4, ((1, 2, -3, 4), (2, -1), (-4, -1)))
        for row in groups:
            before = build_path('sat', row['prefix'], p)
            t = row['target']
            raw = t in routes.RAW
            q = routes.through_prefix(before, t, contract='strict_division')
            inventory(q, sources(p), 6 if raw else 3)
            exact = routes.through_prefix(before, 'normalized-'+t if raw else t)
            inventory(exact, sources(p), 1)
            if raw:
                with self.assertRaises(ValueError):
                    routes.through_prefix(before, t, contract='exact')

    def test_receipt_intersection(self):
        data = registry()
        receipt = current_focused_receipt(verify.RECEIPT, verify.DECLARATIONS)
        self.assertIsNotNone(receipt)
        self.assertEqual(receipt['prefixes']['complete_inventories'], 576)
        self.assertEqual(receipt['labelled']['complete_inventories'], 582)
        self.assertEqual(receipt['labelled']['normalized_inventories'], 194)
        pinned = next(row for row in receipt['registered_consumers'] if row['prefix'])
        raw = next(row for row in receipt['raw_consumers'] if row['prefix'])
        self.assertEqual(color_path_components(data, dict(components=[])), [])
        p = dict(id='sat-palette-registered-routes', evidence='kernel_checked_component',
                 primitive_consumers=pinned['suffix'], exact_route_consumers=[pinned['id'], raw['id']])
        u = dict(id='sat-palette-labeled-color-routes', evidence='kernel_checked_component',
                 primitive_consumers=raw['suffix'], uniform_count_route_consumers=[pinned['id']])
        formal = dict(components=[p, u])
        a, b = color_path_components(data, formal)
        self.assertEqual((a['strict_factor'], b['strict_factor']), (3, 6))
        self.assertIn(pinned['id'], a['registered_suffix_consumers'])
        self.assertNotIn(raw['id'], b['registered_suffix_consumers'])
        self.assertNotIn('exact', b['applicable_contracts'])
        u['uniform_count_route_consumers'].append(raw['id'])
        self.assertIn(raw['id'], color_path_components(data, formal)[1]['registered_suffix_consumers'])
        short = dict(receipt, labelled=dict(receipt['labelled'], normalized_inventories=193))
        with patch('np.optimality.proof_reuse.current_focused_receipt', return_value=short):
            self.assertEqual(color_path_components(data, formal), [a])
        stale = dict(data, implementations=[dict(s, options={}) if s['id'] == raw['suffix'][0] else s
                                             for s in data['implementations']])
        self.assertEqual(color_path_components(stale, formal), [a])
