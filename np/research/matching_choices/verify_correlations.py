"""Audit strict table minima when one-true positions can be correlated."""

import json
from pathlib import Path
import unittest

from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build
from np.research.matching_choices.verify import RECEIPT as BASE
from np.tests.test_matching_correlations import MatchingCorrelations

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPT = 'results/matching-correlations-lean.json'
DECLARATIONS = tuple('MatchingChoices.Joint.' + name for name in (
    'one_extra one_position floor necessary live_iff profiles append_plain forced general sharp'
).split())


def main():
    if not __debug__:
        raise RuntimeError('Assertions required for complete matching checks')
    memory = limit_memory(1450)
    inputs = ('research/matching_choices/verify_correlations.py', 'tests/test_matching_correlations.py')
    with checked_build(ROOT, modules=('CompactCorrelations',), inputs=inputs, receipts=(BASE,),
                       local_roots=(HERE, ROOT/'research/set_matching', ROOT/'research/triples'),
                       namespace='AuditedJointMatching', generated='import CompactCorrelations\n',
                       declarations=DECLARATIONS) as (_, metadata):
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(MatchingCorrelations)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not result.wasSuccessful() or result.testsRun != 3:
            raise RuntimeError('incomplete correlated matching checks')
    report = dict(successful=True, scope='Products of local matching tables on a nonempty support. '
                  'Only the table entries vary. Unused variable blocks are fixed. '
                  'No algorithm for finding a forced position is assumed. '
                  'Physical deletion of one row is tested on finite Python instances.',
                  tests_run=result.testsRun, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
