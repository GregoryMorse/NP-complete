"""Only admit the measured K25-exact-steiner replacement on verified exact prefixes."""

from dataclasses import replace
import unittest
from unittest.mock import patch

from np.model import CNF
from np.lab import oracle_models
from np.optimality.proof_reuse import steiner_rank_components, current_focused_receipt
from np.registry import registry
from np.research.steiner.rank import routes, verify
from np.routing import build_path, route_registry
from np.tests.test_steiner_rank import inventory


class SteinerRankContextTests(unittest.TestCase):
    def test_composed_maps(self):
        p = CNF(5, ((-1, 2, -3, 4, 5), (1, -2, 4)))
        prefix = build_path('sat', ('R02P', 'X01'), p)
        xs = set(oracle_models(p))
        for mode in routes.CONTRACTS:
            r = routes.through_prefix(prefix, contract=mode)
            inventory(r, xs, mode)
        for bad in (replace(prefix, target_id='sat'), replace(prefix, counting='decision_only')):
            with self.assertRaises(ValueError):
                routes.through_prefix(bad)

    def test_proof_gate(self):
        data = registry()
        receipt = current_focused_receipt(verify.RECEIPT, verify.DECLARATIONS)
        self.assertIsNotNone(receipt)
        roster = list(routes.consumers(data, route_registry()))
        self.assertEqual(roster, receipt['registered_consumers'])
        self.assertEqual(len(roster), 49)
        self.assertEqual(receipt['prefixes']['complete_inventories'], 294)
        entry = next(r for r in roster if r['source'] == 'clique')
        family = dict(current=True, exact_routes=[entry['id']])
        direct = dict(id='steiner-registered-exact-routes', evidence='kernel_checked_component',
                      primitive_consumers=['K25-exact-steiner'])
        formal = dict(components=[direct], exact_cover_route_semantics=family)

        def active():
            part, = steiner_rank_components(data, formal)
            return set(part['registered_suffix_consumers'])

        self.assertEqual(active(), {'K25-exact-steiner', entry['id']})
        family['current'] = False
        self.assertEqual(active(), {'K25-exact-steiner'})
        family['current'] = True
        formal['components'] = []
        self.assertFalse(steiner_rank_components(data, formal))
        formal['components'] = [direct]
        changed = dict(data, implementations=[dict(r, options={'changed': True}) if r['id'] == 'K25-exact-steiner'
                                              else r for r in data['implementations']])
        self.assertFalse(steiner_rank_components(changed, formal))
        for section in ('prefixes', 'replay', 'census'):
            for key, value in receipt[section].items():
                stale = dict(receipt, **{section: dict(receipt[section], **{key: value-1})})
                with patch('np.optimality.proof_reuse.current_focused_receipt', return_value=stale):
                    self.assertFalse(steiner_rank_components(data, formal), (section, key))
