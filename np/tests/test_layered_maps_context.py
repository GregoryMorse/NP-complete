"""Only admit the layered suffix on checked, unchanged exact routes."""

from dataclasses import replace
import unittest
from unittest.mock import patch

from np.model import CNF
from np.optimality.proof_reuse import current_focused_receipt, layered_map_components
from np.reductions import encode_with_tag, decode_with_tag
from np.registry import registry
from np.research.layered_maps import routes, verify
from np.routing import build_path, route_registry


class LayerContextTests(unittest.TestCase):
    def test_composed_witnesses(self):
        src = CNF(2, ((1, -2),))
        roster = list(routes.consumers(registry(), route_registry()))
        for row in (r for r in roster if r['source'] == 'sat'):
            before = build_path('sat', row['prefix'], src)
            for mode in routes.CONTRACTS:
                r = routes.through_prefix(before, row['target'], contract=mode)
                for w in ((False, False), (True, False), (True, True)):
                    for tag in range(1+int(mode == 'strict_division')):
                        y = encode_with_tag(r, w, tag)
                        self.assertTrue(r.target.accepts(y))
                        self.assertEqual(decode_with_tag(r, y), (w, tag))
            with self.assertRaises(ValueError):
                routes.through_prefix(replace(before, counting='decision_only'), row['target'])

    def test_intersection(self):
        data = registry()
        receipt = current_focused_receipt(verify.RECEIPT, verify.DECLARATIONS)
        self.assertIsNotNone(receipt)
        roster = list(routes.consumers(data, route_registry()))
        self.assertEqual(roster, receipt['registered_consumers'])
        self.assertEqual(len(roster), 147)
        self.assertEqual(receipt['prefixes']['complete_inventories'], 882)
        row = next(r for r in roster if r['source'] == 'sat')
        step, = row['suffix']
        direct = dict(id='typed-csp-to-graph-maps', evidence='kernel_checked_component',
                      primitive_consumers=[step])
        family = dict(current=True, exact_routes=[row['id']])
        formal = dict(components=[direct], graph_map_route_semantics=family)
        self.assertEqual(layered_map_components(data, dict(formal, components=[])), [])
        part, = layered_map_components(data, formal)
        self.assertEqual(set(part['registered_suffix_consumers']), {step, row['id']})
        family['current'] = False
        partial, = layered_map_components(data, formal)
        self.assertEqual(partial['registered_suffix_consumers'], [step])
        changed = dict(data, implementations=[dict(s, options={}) if s['id'] == step else s
                                               for s in data['implementations']])
        self.assertEqual(layered_map_components(changed, formal), [])
        short = dict(receipt, prefixes=dict(receipt['prefixes'], strict_division_negative=146))
        with patch('np.optimality.proof_reuse.current_focused_receipt', return_value=short):
            self.assertEqual(layered_map_components(data, formal), [])
