"""Regression checks for the six remaining final-stage comparison classes."""
import json
import unittest
from unittest.mock import patch

from np.families.boolean import TripleFormula
from np.families.color_lists import Precoloring3
from np.families.numeric import Knapsack, SubsetSum
from np.families.set_matching import PerfectThreeMatching
from np.graphs import Graph
from np.lab import oracle_models
from np.optimality.atlas_routes import INTERFACES, interface_components
from np.research.atlas.interfaces import verify


class InterfaceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = verify.roster()

    def compare(self, mode, source):
        stages, target = verify.execute(mode, source, self.rows)
        words = set(oracle_models(source))
        for step in stages:
            words = {step.encode(w) for w in words}
        self.assertEqual(words, set(oracle_models(target)))
        return verify.fields(mode, target)

    def test_numeric_fields(self):
        p = Knapsack((4, 8), (9, 3), 4, 6, 5, 5, 5, 5)
        self.assertEqual(self.compare(19, p), [(1, 2), (3, 1), 1, 2, 2, 2, 1, 2])
        for a, xs, bound in ((0, (0, 0), 0), (1, (0, 0), 1), (2**130, (0, 2**130), 1)):
            self.assertEqual(self.compare(18, SubsetSum(xs, a, 140, 140)),
                             [(0, int(bool(xs[1]))), bound, 1, 1])
        self.assertEqual(self.compare(18, SubsetSum((6, 12), 9, 5, 5)), [(2, 4), 3, 3, 2])

    def test_indexed_positions(self):
        p = TripleFormula(3, ((1, 1, 2), (2, 1, 1)), 'positive-1-in-3sat')
        self.assertEqual(self.compare(12, p), [3, ((1, 1, 2),)])
        p = PerfectThreeMatching(2, ((0, 1, 0),))
        self.assertEqual(self.compare(0, p)[0], 6)
        self.assertEqual(self.compare(4, p), [1, -1, ()])
        p = PerfectThreeMatching(2, ((0, 0, 0), (1, 1, 1), (1, 0, 1)))
        self.assertEqual(self.compare(2, p), [3, 2, ((0, 2), (1, 2))])
        self.assertEqual(self.compare(3, p), [3, 2, ((0, 1),)])
        self.assertEqual(self.compare(4, p), [3, 1, ((0, 2), (1, 2))])

    def test_disjoint_colors_only(self):
        g = Graph(3, ((0, 1), (0, 2)), False)
        for c, expected in ((0, g.edges), (1, ((0, 2),))):
            p = Precoloring3(g, ((0, 0), (1, c)))
            self.assertEqual(self.compare(5, p)[1], expected)

    def test_receipt_gate(self):
        report = json.loads((verify.ROOT/verify.RECEIPT).read_bytes())
        self.assertEqual(set(report['audited_declarations']), set(verify.DECLARATIONS))
        self.assertLess(report['peak_job_commit_bytes'], 2*1024**3)
        with patch('np.optimality.proof_reuse.current_focused_receipt', return_value=report):
            report['replay']['target_candidates'] -= 1
            self.assertEqual(interface_components(), [])
            report['replay']['target_candidates'] += 1
            report['sha256'].pop('research/atlas/interfaces/AtlasScale.lean')
            self.assertEqual(interface_components(), [])

    def test_scoped_union(self):
        atlas = json.loads((verify.ROOT/'optimality_atlas.json').read_bytes())
        components = {c['id']: c for c in atlas['shared_formal_components']['components']}
        attached = interface_components()
        self.assertEqual(len(attached), len(INTERFACES))
        for c in attached:
            self.assertEqual(c, components[c['id']])
            self.assertFalse(c['full_route_optimality'])
            self.assertFalse(c['full_primitive_optimality'])
        self.assertEqual({(r['family'], r['program']) for c in attached for r in c['scoped_route_cells']},
                         {(r['class'], r['atlas_id']) for r in verify.entries()})
        counted = {(r['source'], r['target']) for key, c in components.items()
                   if key.startswith('computed-') for r in c.get('scoped_route_cells', ())}
        portfolio = components['exact-route-portfolio']['scoped_route_cells']
        self.assertEqual(len(counted), 390)
        self.assertEqual(counted, {(r['source'], r['target']) for r in portfolio})


if __name__ == '__main__':
    unittest.main()
