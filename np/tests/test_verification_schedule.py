"""Guard complete, nonduplicated verification and propagation of failures."""

import unittest
from np.tools.verify_all import schedule, combine_results


def case(module, name='runTest'):
    return type('Synthetic', (unittest.TestCase,), {'__module__': module})(name)


class VerificationScheduleTests(unittest.TestCase):
    def test_nested_suite_keeps_every_case_once_and_places_family_evidence_first(self):
        first = case('np.tests.test_boolean_family')
        second = case('test_walks')
        other = case('test_formal_artifacts')
        groups, rest = schedule(unittest.TestSuite([first, unittest.TestSuite([other, second])]))
        self.assertEqual(groups['boolean'], [first])
        self.assertEqual(groups['walks'], [second])
        self.assertEqual(rest, [other])
        self.assertEqual(sum(map(len, groups.values()))+len(rest), 3)
        with self.assertRaises(ValueError):
            schedule(unittest.TestSuite([first, first]))

    def test_aggregate_cannot_hide_a_family_failure_error_or_unexpected_success(self):
        for field in ('failures', 'errors', 'unexpectedSuccesses'):
            good, bad = unittest.TestResult(), unittest.TestResult()
            good.testsRun, bad.testsRun = 3, 2
            getattr(bad, field).append(case('test_synthetic'))
            aggregate = combine_results([good, bad])
            self.assertEqual(aggregate.testsRun, 5)
            self.assertFalse(aggregate.wasSuccessful())
            self.assertEqual(getattr(aggregate, field), getattr(bad, field))
        self.assertTrue(combine_results([unittest.TestResult()]).wasSuccessful())


if __name__ == '__main__':
    unittest.main()
