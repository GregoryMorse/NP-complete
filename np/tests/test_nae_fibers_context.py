"""Only admit the measured B03-3sat-nae-3sat replacement on verified exact prefixes."""

from dataclasses import replace
import unittest
from unittest.mock import patch

from np.model import CNF
from np.lab import oracle_models
from np.optimality.proof_reuse import nae_fiber_components, current_focused_receipt
from np.registry import registry
from np.research.nae_reverse.fibers import routes, verify
from np.routing import build_path, route_registry
from np.tests.test_nae_fibers import inventory


class NaeFiberContextTests(unittest.TestCase):
    def test_composed_maps(self):
        p = CNF(5, ((-1, 2, -3, 4, 5), (1, -2, 4)))
        prefix = build_path('sat', ('R02P',), p)
        xs = set(oracle_models(p))
        for mode in routes.CONTRACTS:
            r = routes.through_prefix(prefix, contract=mode)
            inventory(r, xs, mode)
        for bad in (replace(prefix, target_id='exact-cover'), replace(prefix, counting='decision_only')):
            with self.assertRaises(ValueError):
                routes.through_prefix(bad)

    def test_proof_gate(self):
        data = registry()
        receipt = current_focused_receipt(verify.RECEIPT, verify.DECLARATIONS)
        self.assertIsNotNone(receipt)
        roster = list(routes.raw_consumers(data, route_registry()))
        self.assertEqual(roster, receipt['raw_consumers'])
        self.assertEqual(len(roster), 48)
        self.assertEqual(receipt['labelled']['complete_inventories'], 288)
        entry = next(r for r in roster if r['source'] == 'clique')
        direct = dict(id='nae-reverse-registered-routes', evidence='kernel_checked_component',
                      primitive_consumers=['B03-3sat-nae-3sat'])
        direct['uniform_count_route_consumers'] = [entry['id']]
        formal = dict(components=[direct])

        def active():
            part, = nae_fiber_components(data, formal)
            return set(part['registered_suffix_consumers'])

        self.assertEqual(active(), {'B03-3sat-nae-3sat', entry['id']})
        direct['uniform_count_route_consumers'] = []
        self.assertEqual(active(), {'B03-3sat-nae-3sat'})
        direct['uniform_count_route_consumers'] = [entry['id']]
        formal['components'] = []
        self.assertFalse(nae_fiber_components(data, formal))
        formal['components'] = [direct]
        changed = dict(data, implementations=[dict(r, options={'changed': True}) if r['id'] == 'B03-3sat-nae-3sat'
                                              else r for r in data['implementations']])
        self.assertFalse(nae_fiber_components(changed, formal))
        for section in ('labelled', 'replay', 'census'):
            for key, value in receipt[section].items():
                stale = dict(receipt, **{section: dict(receipt[section], **{key: value-1})})
                with patch('np.optimality.proof_reuse.current_focused_receipt', return_value=stale):
                    self.assertFalse(nae_fiber_components(data, formal), (section, key))
