"""Audit local matching price proofs separately from full route evidence."""

import json
from pathlib import Path
import unittest

from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build
from np.tests.test_matching_choices import MatchingChoices

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPT = 'results/matching-choices-lean.json'
INPUTS = (
    'research/matching_choices/routes.py', 'research/matching_choices/verify.py',
    'tests/test_matching_choices.py', 'research/lean_route_build.py',
    'research/graph_deletion/lean_replay.py', 'research/graph_deletion/verify_fan.py',
    'model.py', 'classic.py', 'reductions.py', 'optimality/memory.py',
    'families/common.py', 'families/boolean.py', 'families/set_matching.py',
    'families/independent_sets.py', 'families/exact_cover.py',
)
DECLARATIONS = tuple('MatchingChoices.' + name for name in (
    'single positive minimum diff distance two_ports strict_minimum complete achieved'
).split())


def main():
    memory = limit_memory(1150)
    with checked_build(ROOT, modules=('Clause',), local_roots=(HERE,), inputs=INPUTS,
                       receipts=(), namespace='AuditedMatchingChoices', generated='import Clause\n',
                       declarations=DECLARATIONS) as (_, metadata):
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(MatchingChoices)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not result.wasSuccessful() or result.testsRun != 3:
            raise RuntimeError('incomplete matching checks')
    report = dict(successful=True, scope='Local coordinate tables only. The new full Python '
                  'compiler has finite checks. No registration or route promotion.',
                  tables=8**6, tests_run=result.testsRun, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
