"""Keep the complete witness-choice exclusion and actual typed examples replayable."""
import json
from pathlib import Path
import unittest

from np.research.word_addition.verify import check_fixtures

ROOT = Path(__file__).resolve().parents[1]/'research/word_addition'


class WordAdditionMinimumTests(unittest.TestCase):
    def test_complete_certificate_native_counts_and_typed_inverse_examples(self):
        result = check_fixtures((ROOT/'examples.json').read_text(encoding='utf-8'))
        self.assertEqual(result['certificate'], dict(nodes=119,negative_leaves=60,
                         complete_catalogue_rows=379,clause_count_bound=None))
        self.assertEqual(result['native']['exact_models'],16)
        self.assertEqual(result['native']['strict_models'],32)
        self.assertEqual(result['native']['source_inverse_pairs'],48)
        self.assertEqual(result['native']['target_inverse_pairs'],48)
        self.assertEqual(result['rejected_corruptions'],8)
        self.assertEqual(result['native_rejected_corruptions'],8)

    def test_certificate_does_not_claim_an_unrestricted_or_clause_cost_optimum(self):
        certificate=json.loads((ROOT/'certificate.json').read_text(encoding='utf-8'))
        self.assertEqual((certificate['boundary'],certificate['private'],certificate['maximum_clause_width']),(6,1,3))
        self.assertIsNone(certificate['clause_count_bound'])
        self.assertFalse(certificate['whole_reduction_optimality'])
        self.assertEqual(certificate['contract'],'decision')


if __name__=='__main__':
    unittest.main()
