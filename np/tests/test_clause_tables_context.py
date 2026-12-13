"""Only promote complete, current table proofs on checked exact prefixes."""

from dataclasses import replace
import unittest
from unittest.mock import patch

from np.model import CNF
from np.optimality.proof_reuse import clause_table_components, current_focused_receipt
from np.registry import registry
from np.research.finite_tables.compiled import routes, verify
from np.routing import build_path, route_registry
from np.tests.test_clause_tables import inventory, sources, variants


class ClauseTableContextTests(unittest.TestCase):
    def test_composed_maps(self):
        src = CNF(5, ((-1, 2, -3, 4, 5), (2, 4)))
        prefix = build_path('sat', ('R02P',), src)
        xs = sources(src)
        for t in routes.CAP:
            for mode, save in variants():
                r = routes.through_prefix(prefix, t, contract=mode, save_variable=save)
                inventory(r, xs, mode == 'strict_division')
            for invalid in (replace(prefix, target_id='clique'), replace(prefix, counting='decision_only')):
                with self.assertRaises(ValueError):
                    routes.through_prefix(invalid, t)

    def test_proof_gate(self):
        data = registry()
        receipt = current_focused_receipt(verify.RECEIPT, verify.DECLARATIONS)
        self.assertIsNotNone(receipt)
        roster = list(routes.consumers(data, route_registry()))
        self.assertEqual(roster, receipt['registered_consumers'])
        self.assertEqual(len(roster), 86)
        self.assertEqual(receipt['prefixes']['complete_inventories'], 516)
        row = next(r for r in roster if r['source'] == 'clique' and r['target'] == 'binary-csp')
        family = dict(current=True, exact_routes=[row['id']])
        direct = dict(id='typed-sat-to-table-prefix', evidence='kernel_checked_component',
                      primitive_consumers=['C06-sat', 'C06-3sat'])
        binary = dict(id='typed-binary-table-endpoints', evidence='kernel_checked_component',
                      primitive_consumers=['C07'])
        formal = dict(components=[direct, binary], csp_route_semantics=family)

        def active():
            part, = clause_table_components(data, formal)
            return set(part['registered_suffix_consumers'])

        both = {'C06-sat', 'C06-3sat'}
        self.assertEqual(active(), both | {row['id']})
        family['current'] = False
        self.assertEqual(active(), both)
        family['current'] = True
        formal['components'] = [direct]
        self.assertEqual(active(), both)
        formal['components'] = [binary]
        self.assertFalse(clause_table_components(data, formal))
        formal['components'] = [direct, binary]
        altered = dict(data, implementations=[dict(s, options={'changed': True}) if s['id'] == 'C07'
                                               else s for s in data['implementations']])
        self.assertFalse(clause_table_components(altered, formal))
        for section in ('prefixes', 'replay'):
            for key, value in receipt[section].items():
                short = dict(receipt, **{section: dict(receipt[section], **{key: value-1})})
                with patch('np.optimality.proof_reuse.current_focused_receipt', return_value=short):
                    self.assertFalse(clause_table_components(data, formal), key)
