"""Separate typed registry compositions from the terminal optimizer and raw grid."""

from collections import Counter
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from np.optimality.atlas import registry_proofs
from np.optimality.atlas_routes import basis_components
from np.optimality.proof_reuse import (
    current_focused_receipt, family_exact_routes, normalized_color_route_components,
)
from np.registry import registry
from np.research.atlas.basis import verify as basis
from np.research.color_tables import normalized_routes as routes, verify_normalized_routes as audit
from np.routing import route_registry


ROOT = Path(__file__).resolve().parents[1]
MOCK = 'np.optimality.proof_reuse.current_focused_receipt'


class RegistryRouteTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.atlas = json.loads((ROOT/'optimality_atlas.json').read_bytes())
        cls.data, cls.catalogue = registry(), route_registry()

    def test_entire_registered_roster_by_contract(self):
        formal = self.atlas['shared_formal_components']
        exact, uniform = family_exact_routes(formal), set()
        for c in formal['components']:
            if c['evidence'] == 'kernel_checked_component':
                exact.update(c.get('exact_route_consumers', ()))
                uniform.update(c.get('uniform_count_route_consumers', ()))
        rows = self.catalogue['routes']
        self.assertEqual(exact, {r['id'] for r in rows if r['counting'] == 'bijective'})
        self.assertEqual(uniform, {r['id'] for r in rows if r['counting'] == 'constant_factor'})
        summary = registry_proofs(rows, self.atlas['selected_problems'], exact, uniform)
        self.assertEqual(summary, self.atlas['registered_route_semantics'])
        self.assertEqual((len(exact), len(uniform)), (2459, 203))
        self.assertEqual(summary['bijective']['checked_outside_raw_grid'], 376)
        self.assertEqual(summary['constant_factor']['checked_outside_raw_grid'], 16)
        for group in summary.values():
            self.assertEqual(group['missing'], [])
        self.assertEqual(self.atlas['globally_proven_cells'], 0)
        self.assertEqual(self.atlas['scoped_route_optimality_cells'], 2500)

    def test_partial_or_mislabeled_roster(self):
        rows = [dict(id='r', source='a', target='b', counting='constant_factor')]
        self.assertEqual(registry_proofs(rows, ['a'], set(), set())['constant_factor']['missing'], ['r'])
        for exact, uniform in [({'r'}, set()), (set(), {'wrong'}), ({'r'}, {'r'})]:
            with self.assertRaises(ValueError):
                registry_proofs(rows, ['a'], exact, uniform)

    def test_normalized_origins(self):
        rows = routes.selected(self.data, self.catalogue)
        groups = normalized_color_route_components(self.data)
        self.assertEqual(len(groups), 2)
        receipt = current_focused_receipt(audit.RECEIPT, routes.PROBES)
        self.assertEqual(len(receipt['audited_declarations']), 4 * len(rows) + len(routes.PROBES))
        for group, key, kind in zip(groups, ['exact_route_consumers', 'uniform_count_route_consumers'],
                                    ['bijective', 'constant_factor'], strict=True):
            self.assertFalse(group['full_route_optimality'])
            self.assertEqual(group[key], [r['id'] for r in rows if r['counting'] == kind])
            self.assertTrue(set(group['theorems']) <= receipt['audited_declarations'].keys())
        self.assertEqual(Counter(r.get('count_factor', 1) for r in rows), {1:91, 2:4, 6:4})
        totals = sum((Counter(r) for r in receipt['profiles'].values()), Counter())
        self.assertEqual(totals, dict(profiles=281, originals=265, lifts=337, multiple=83,
                                     complete=194, positive=182, negative=99))

    def test_normalized_admission_needs_the_actual_program_tags_and_boundary_profiles(self):
        r = current_focused_receipt(audit.RECEIPT, routes.PROBES)
        last = r['routes'][-1]
        theorem = next(name for name in r['audited_declarations'] if name.endswith('_counts'))
        for changes in [dict(program_sha256='wrong'), dict(factors=r['factors'] | {last:[1]}),
                        dict(profiles=r['profiles'] | {last:{'positive':1}}),
                        dict(audited_declarations={k:v for k,v in r['audited_declarations'].items() if k != theorem})]:
            with patch(MOCK, return_value=r | changes):
                self.assertEqual(normalized_color_route_components(self.data), [])

    def test_subsumption_scopes(self):
        linear, component, conflicts = basis_components()
        self.assertEqual(conflicts['id'], 'computed-star-conflicts')
        self.assertEqual([(c['source'],c['target']) for c in conflicts['scoped_route_cells']], [('steiner-tree','3sat')])
        self.assertEqual(linear['id'], 'computed-linear-bounds')
        self.assertEqual(len(linear['scoped_route_cells']), 69)
        self.assertEqual({r['family'] for r in linear['scoped_route_cells']}, {'bounds'})
        self.assertFalse(component['full_route_optimality'])
        receipt = current_focused_receipt(basis.RECEIPT, basis.DECLARATIONS)
        self.assertEqual(len(receipt['audited_declarations']), len(basis.DECLARATIONS))
        cells = component['scoped_route_cells']
        self.assertEqual(Counter(c['family'] for c in cells),
                         dict(clauses=75, gates=47, penalties=49, palette=49))
        self.assertEqual(sum(c['bypass_profiles'] for c in cells), 1)
        self.assertEqual(len({(c['source'], c['target']) for c in cells}), 220)
        self.assertEqual(receipt['replay']['profiles'], 1178)
        self.assertEqual(receipt['replay']['linear_profiles'], 293)
        for key, count in dict(conflict_profiles=1106, conflict_words=34763, star_profiles=17, star_words=1024).items():
            self.assertEqual(receipt['replay'][key], count)
        with patch(MOCK, return_value=receipt | dict(replay=receipt['replay'] | dict(star_words=0))):
            self.assertEqual(basis_components(), [])
        self.assertEqual({(c['source'], c['target']) for c in cells},
                         {(c['source'], c['target']) for c in self.atlas['cells']
                          if component['id'] in c.get('lean_scoped_route_components', [])})
        with patch(MOCK, return_value=receipt | dict(plans={})):
            self.assertEqual(basis_components(), [])
