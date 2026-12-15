"""Cross-check the compact Max Cut compiler and fail closed on stale evidence."""
import json
import unittest
from unittest.mock import patch

from np.model import CNF
from np.optimality.atlas_routes import square_components
from np.research.atlas.square import verify
from np.research.atlas.terminal import compact_cut, cut_recipe


class SquareContacts(unittest.TestCase):
    def test_graph_census(self):
        self.assertEqual(verify.census(), dict(graphs=1098, copy=27, invert=50,
                                               tight_copy=1, tight_invert=2))

    def test_projected_counts(self):
        for rows, expected in [
            (((1, -2),), 3), (((1, -2),)*2, 3), (((1, 1),), 2), (((1, -1),), 4),
            (((1, 2), (-1, 2), (1, -2), (-1, -2)), 0), (((1,), (-1,), (1, 2)), 0),
        ]:
            with self.subTest(rows=rows):
                p = CNF(2, rows)
                q = compact_cut(p, '3sat').target
                self.assertEqual(verify.count_by_projection(q, 1+cut_recipe(p)['variables']), expected)

    def test_receipt(self):
        component, = square_components()
        self.assertEqual(component['id'], 'computed-square-contacts')
        cells = component['scoped_route_cells']
        self.assertEqual(len({c['source'] for c in cells}), 49)
        self.assertEqual({c['target'] for c in cells}, {'max-cut'})
        self.assertFalse(component['full_route_optimality'])
        self.assertFalse(component['full_primitive_optimality'])
        report = json.loads((verify.ROOT/verify.RECEIPT).read_bytes())
        self.assertEqual(set(report['audited_declarations']), set(verify.DECLARATIONS))
        for field in ('ContactGuards', 'SquareMinimum', 'SquareCut', 'SquarePlan',
                      'SquareBlock', 'SquareProbes'):
            self.assertIn('research/atlas/square/'+field+'.lean', report['sha256'])
        self.assertEqual(report['replay']['trials'], 2240)
        self.assertEqual(report['replay']['cut_words'], 296034)
        self.assertEqual(report['replay']['projected'], 250)
        self.assertLess(report['peak_job_commit_bytes'], 2*1024**3)

    def test_bad_evidence(self):
        report = json.loads((verify.ROOT/verify.RECEIPT).read_bytes())
        with patch('np.optimality.proof_reuse.current_focused_receipt', return_value=report):
            report['replay']['trials'] -= 1
            self.assertEqual(square_components(), [])
            report['replay']['trials'] += 1
            report['plans'][next(iter(report['plans']))][0] = -1
            self.assertEqual(square_components(), [])


if __name__ == '__main__':
    unittest.main()
