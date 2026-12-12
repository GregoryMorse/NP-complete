"""Ordinary count capacity is a one-coordinate optimum for explicitly typed plans."""

from collections import Counter
import json
from itertools import product
from unittest import TestCase
from unittest.mock import patch

from np.model import CNF
from np.optimality import proof_reuse
from np.reductions import encode_with_tag, recover_count
from np.registry import registry
from np.research.witness_width import plans, verify


class WitnessWidthTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = registry()
        cls.rows = plans.roster(cls.data)
        cls.report = json.loads((verify.ROOT / plans.RECEIPT).read_bytes())

    def test_scopes_and_audited_declarations(self):
        parts = proof_reuse.witness_width_components(self.data)
        self.assertEqual(len(parts), 2)
        self.assertEqual(self.report['plans'], self.rows)
        self.assertEqual(self.report['generated_sha256'], plans.digest(self.rows))
        self.assertEqual(verify.check_graphs(), self.report['graph_checks'])
        self.assertEqual(set(self.report['audited_declarations']),
                         {*verify.COMMON, *(row['declaration'] for row in self.rows)})
        self.assertTrue(all(set(items) <= {'propext', 'Classical.choice', 'Quot.sound'}
                            for items in self.report['audited_declarations'].values()))
        self.assertEqual(self.report['replay']['lean_round_trips'],
                         31 * sum(1 << r['extra_bits'] for r in self.rows))
        cube = self.report['signed_cube']
        self.assertEqual((cube['instances'], cube['negative'], cube['target_models']),
                         (12 * 256, 12, 18432))
        self.assertEqual([len(p['witness_width_plans']) for p in parts], [59, 30])
        self.assertEqual([len(p['scoped_route_cells']) for p in parts], [56, 30])
        self.assertEqual({name for name, *_ in plans.primitives()},
                         {step for r in self.rows if len(r['steps']) == 1 for step in r['steps']})
        self.assertFalse(any(r['source'] == r['target'] for r in self.rows))
        self.assertFalse(any(p['full_primitive_optimality'] or p['full_route_optimality'] for p in parts))

    def test_changed_bindings_lose_evidence(self):
        data = registry()
        entry = next(r for r in data['implementations'] if r['id'] == 'V03-clique')
        entry['options']['encoding'] = 'unit-rhs'
        self.assertEqual(proof_reuse.witness_width_components(data), [])
        for change in (dict(plans=self.rows[:-1]), dict(generated_sha256='wrong'), dict(sha256={})):
            with patch.object(proof_reuse, 'current_focused_receipt', return_value=dict(self.report, **change)):
                self.assertEqual(proof_reuse.witness_width_components(self.data), [])

    def test_complete_codec_on_each_plan(self):
        fixtures = verify.seeds(2)
        stats = Counter()
        for row in self.rows:
            verify.inventory(row, fixtures[row['source']], 4, stats)
        self.assertEqual((stats['exact_positive'], stats['strict_positive']), (59, 30))

    def test_cube_empty_clause_and_zero_model_tags(self):
        # Each ternary clause removes its own distinct assignment.
        rows = [r for r in self.rows if r['source'] == '3sat' and r['target'] == 'circuit-sat']
        self.assertEqual({r['extra_bits'] for r in rows}, {0, 1})
        cube = tuple(product((1, -1), (2, -2), (3, -3)))
        for row in rows:
            stats = Counter()
            for clauses, count in [((), 8), (cube[:-1], 1), (cube, 0), (((),), 0), (((1, -1),), 8)]:
                verify.inventory(row, CNF(3, clauses), count, stats)
            impossible = plans.build(row, CNF(3, ((),)))
            self.assertEqual(verify.width(impossible.target), 0)
            self.assertRaises(ValueError, encode_with_tag, impossible, (False,)*3, 0)
            if row['extra_bits']:
                self.assertRaises(ValueError, recover_count, impossible, 1)
                self.assertRaises(ValueError, encode_with_tag, plans.build(row, CNF(0, ())), (), 2)
