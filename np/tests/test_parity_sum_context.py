"""Keep the finite parity-slice experiment reproducible and separate from proofs."""
import hashlib
import json
from pathlib import Path
import unittest

from np.research.arithmetic_frontend.parity_sum import calculate


class ParitySumContextTests(unittest.TestCase):
    def test_exhaustive_census_matches_independent_pair_partition_constructions(self):
        root = Path(__file__).resolve().parents[1]
        source = root/'research/arithmetic_frontend/parity_sum.py'
        report = json.loads(source.with_suffix('.json').read_text(encoding='utf-8'))
        self.assertEqual(report['source_sha256'], hashlib.sha256(source.read_bytes()).hexdigest())
        calculated = calculate()
        self.assertEqual({k: report[k] for k in calculated}, calculated)
        self.assertEqual(report['evidence'], 'independent_finite_census')
        self.assertEqual(report['all_binary_relations'], 4170)
        self.assertEqual(report['parity_cardinality_histogram'], {'0': 1, '1': 8, '2': 28, '3': 24, '4': 6})
        independent = set()
        for a, b, c, d in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)):
            for flag in (0, 1):
                mask = sum(1 << u for u in range(16)
                           if ((u >> a ^ u >> b) & 1) == flag
                           and ((u >> c ^ u >> d) & 1) == flag)
                independent.add(mask)
        self.assertEqual({row['mask'] for row in report['maximal_relations']}, independent)
        self.assertTrue(all(row['minimum_clauses'] == 4 for row in report['maximal_relations']))
        self.assertEqual(len(report['complementary_splits']), 3)
        for first, second in report['complementary_splits']:
            self.assertEqual(first & second, 0)
            self.assertEqual(first | second, report['parity_mask'])


if __name__ == '__main__':
    unittest.main()
