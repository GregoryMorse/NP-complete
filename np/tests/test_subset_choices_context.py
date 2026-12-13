"""Audit the scope of route substitution and the intersection with current proofs."""

from dataclasses import replace
import unittest
from unittest.mock import patch

from np.model import CNF
from np.optimality.proof_reuse import current_focused_receipt, subset_choice_components
from np.reductions import encode_with_tag, decode_with_tag
from np.registry import registry
from np.research.subset_choices import routes, verify
from np.routing import build_path, route_registry


class SubsetContextTests(unittest.TestCase):
    def test_composed_maps(self):
        src = CNF(4, ((1, 2, 3, 4), (-2,)))
        before = build_path('sat', ('R02P',), src)
        xs = verify.sources(src)
        for t in routes.TARGETS:
            for mode, unit in verify.variants(before.target):
                r = routes.through_prefix(before, t, contract=mode, unit=unit)
                ys = set(verify.models(r.target, before.target, mode, (r.metadata or {}).get('clone')))
                self.assertEqual(set(map(r.decode, ys)), set(xs))
                if mode != 'decision':
                    for y in ys:
                        self.assertEqual(encode_with_tag(r, *decode_with_tag(r, y)), y)
                    self.assertEqual(len(ys), len(xs)*(1+int(mode == 'strict_division')))
            with self.assertRaises(ValueError):
                routes.through_prefix(replace(before, counting='decision_only'), t)

    def test_registered_intersection(self):
        data = registry()
        receipt = current_focused_receipt(verify.RECEIPT, verify.DECLARATIONS)
        self.assertIsNotNone(receipt)
        roster = list(routes.consumers(data, route_registry()))
        self.assertEqual(roster, receipt['registered_consumers'])
        self.assertEqual(len(roster), 172)
        self.assertEqual(receipt['prefixes']['complete_inventories'], 1032)
        row = next(r for r in roster if r['source'] == 'sat' and r['target'] == 'clique')
        family = dict(current=True, exact_routes=[row['id']])
        direct = dict(id='sat-to-independent-tuples', evidence='kernel_checked_component',
                      primitive_consumers=['S01'])
        adapter = dict(id='graph-subset-duality-semantics', evidence='kernel_checked_component',
                       primitive_consumers=row['suffix'][1:])
        formal = dict(components=[direct, adapter], subset_destination_route_semantics=family)
        self.assertFalse(subset_choice_components(data, dict(formal, components=[adapter])))
        part, = subset_choice_components(data, formal)
        self.assertEqual(set(part['registered_suffix_consumers']), {'S01', row['id']})
        partial, = subset_choice_components(data, dict(formal, components=[direct]))
        self.assertEqual(partial['registered_suffix_consumers'], ['S01'])
        family['current'] = False
        partial, = subset_choice_components(data, formal)
        self.assertEqual(partial['registered_suffix_consumers'], ['S01'])
        changed = dict(data, implementations=[dict(s, options={}) if s['id'] == row['suffix'][-1]
                                              else s for s in data['implementations']])
        self.assertFalse(subset_choice_components(changed, formal))
        for key in ('clique_edge_first', *(m+'_negative' for m in routes.CONTRACTS)):
            short = dict(receipt, prefixes=dict(receipt['prefixes'], **{key: receipt['prefixes'][key]-1}))
            with patch('np.optimality.proof_reuse.current_focused_receipt', return_value=short):
                self.assertFalse(subset_choice_components(data, formal))
        for key in ('clique_inputs', 'clique_tradeoffs', 'clique_layouts', 'clique_round_trips'):
            short = dict(receipt, replay=dict(receipt['replay'], **{key: receipt['replay'][key]-1}))
            with patch('np.optimality.proof_reuse.current_focused_receipt', return_value=short):
                self.assertFalse(subset_choice_components(data, formal))
