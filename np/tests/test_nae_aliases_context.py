"""Require current kernel evidence and the appropriate counted prefix for B06."""

from dataclasses import replace
import unittest
from unittest.mock import patch

from np.model import CNF
from np.optimality.proof_reuse import current_focused_receipt, nae_alias_components
from np.registry import registry
from np.research.nae_reverse.aliases import routes, verify
from np.routing import build_path, route_registry
from np.tests.test_nae_aliases import inventory, sources


class NaeAliasContextTests(unittest.TestCase):
    def test_composed_maps(self):
        p = CNF(4, ((-1, 2, -3, 4), (1, -2, 4)))
        prefix = build_path('sat', ('R02P',), p)
        for mode in routes.CONTRACTS:
            r = routes.through_prefix(prefix, contract=mode)
            inventory(r, sources(p), mode)
            self.assertEqual(r.target.normalized, mode == 'exact')
        for bad in (replace(prefix, target_id='exact-cover'), replace(prefix, counting='decision_only')):
            with self.assertRaises(ValueError):
                routes.through_prefix(bad)

    def test_separate_proof_gates(self):
        receipt = current_focused_receipt(verify.RECEIPT, verify.DECLARATIONS)
        self.assertIsNotNone(receipt)
        data = registry()
        roster = list(routes.raw_consumers(data, route_registry()))
        self.assertEqual(roster, receipt['raw_consumers'])
        self.assertEqual(len(roster), 48)
        self.assertEqual(list(routes.consumers(data, route_registry())), receipt['registered_consumers'])
        entry = next(r for r in roster if r['source'] == 'clique')
        direct = dict(id='positive-nae-registered-routes', evidence='kernel_checked_component',
                      primitive_consumers=[routes.STEP], uniform_count_route_consumers=[entry['id']])
        formal = dict(components=[direct])

        def active():
            return {r for part in nae_alias_components(data, formal)
                    for r in part['registered_suffix_consumers']}

        self.assertEqual(active(), {routes.STEP, entry['id']})
        direct['uniform_count_route_consumers'] = []
        self.assertEqual(active(), {routes.STEP})
        direct['uniform_count_route_consumers'] = [entry['id']]
        self.assertFalse(nae_alias_components(data, dict(components=[])))
        changed = dict(data, implementations=[dict(r, options={'changed': True}) if r['id'] == routes.STEP
                                              else r for r in data['implementations']])
        self.assertFalse(nae_alias_components(changed, formal))
        for section in ('labelled', 'prefixes', 'replay', 'census'):
            expect = {'labelled': {routes.STEP}, 'prefixes': {entry['id']}}.get(section, set())
            for key, value in receipt[section].items():
                stale = dict(receipt, **{section: dict(receipt[section], **{key: value-1})})
                with patch('np.optimality.proof_reuse.current_focused_receipt', return_value=stale):
                    self.assertEqual(active(), expect, (section, key))
