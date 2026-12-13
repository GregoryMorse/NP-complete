"""Only count checked registered steps and explicitly verified CSP identity inputs."""

from dataclasses import replace
import unittest
from unittest.mock import patch

from np.families.csp import FiniteCSP
from np.optimality.proof_reuse import current_focused_receipt, table_support_components
from np.registry import registry
from np.research.finite_tables.support import routes, verify
from np.routing import build_path, route_registry


class TableSupportContextTests(unittest.TestCase):
    def test_exact_input_required(self):
        p = FiniteCSP(((1, 2),), (((0,), ((1,),)),))
        prefix = build_path('finite-csp', (), p)
        for changed in (replace(prefix, target_id='binary-csp'), replace(prefix, counting='decision_only')):
            with self.assertRaises(ValueError):
                routes.through_prefix(changed)
        with self.assertRaises(ValueError):
            routes.build(None)

    def test_registered_and_diagonal_evidence(self):
        data = registry()
        receipt = current_focused_receipt(verify.RECEIPT, verify.DECLARATIONS)
        self.assertIsNotNone(receipt)
        roster = list(routes.consumers(data, route_registry()))
        self.assertEqual(roster, receipt['registered_consumers'])
        self.assertEqual(len(roster), 98)
        self.assertEqual(receipt['identity_inputs'], list(routes.identities(data)))
        graph = dict(id='typed-graph-maps-to-binary-csp', evidence='kernel_checked_component',
                     primitive_consumers=['GM06-graph-homomorphism'])
        table = dict(id='typed-binary-table-endpoints', evidence='kernel_checked_component',
                     primitive_consumers=['C08'])
        route = 'C10-graph-homomorphism-finite-csp'
        family = dict(current=True, exact_routes=[route])
        formal = dict(components=[graph, table], graph_map_route_semantics=family)

        def active():
            part, = table_support_components(data, formal)
            self.assertEqual(set(part['identity_inputs']), set(routes.TARGETS))
            self.assertEqual(len(part['scoped_route_cells']), len(part['registered_suffix_consumers'])+2)
            return set(part['registered_suffix_consumers'])

        direct = 'GM06-graph-homomorphism'
        self.assertEqual(active(), {direct, 'C08', route})
        family['current'] = False
        self.assertEqual(active(), {direct, 'C08'})
        family['current'] = True
        formal['components'] = [graph]
        self.assertEqual(active(), {direct})
        formal['components'] = [graph, table]
        changed = dict(data, implementations=[dict(r, options={'stale': True}) if r['id'] == direct
                                              else r for r in data['implementations']])
        self.assertFalse(table_support_components(changed, formal))
        for section in ('prefixes', 'identities', 'replay', 'census'):
            for key, value in receipt[section].items():
                short = dict(receipt, **{section: dict(receipt[section], **{key: value-1})})
                with patch('np.optimality.proof_reuse.current_focused_receipt', return_value=short):
                    self.assertFalse(table_support_components(data, formal), (section, key))
        with patch('np.optimality.proof_reuse.current_focused_receipt',
                   return_value=dict(receipt, identity_inputs=[])):
            self.assertFalse(table_support_components(data, formal))
