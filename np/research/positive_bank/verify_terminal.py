"""Audit the local OR witnesses and the exact joint layout criterion."""

from itertools import product
import json
from pathlib import Path
import unittest

from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build
from np.research.positive_bank import terminal
from np.research.positive_bank.verify import RECEIPT as BASE
from np.tests.test_terminal_orientation import TerminalTests, census

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULE = 'AuditedTerminalChoice'
RECEIPT = 'results/terminal-orientation-lean.json'
DECLARATIONS = tuple('PositiveBank.Orientation.' + name for name in (
    'conflict mixed_iff twist_eval turn_clean layout_iff split_iff no_split floor '
    'signs one_lift local_exact swap clause witnesses budget order floor_cost'
).split())


def compare(replay):
    expected = []
    p = CNF(3, ((1, 2, 3),))
    for mask in sorted(terminal.BOTH):
        two, x, y, z = terminal.oriented(p.clauses[0], mask)
        step = terminal.signed(p, (mask,))
        ports = (x, -y, -z) if two else (-x, y, z)
        for word in product((False, True), repeat=3):
            values = tuple(terminal.literal(word, i) for i in ports)
            aux = terminal.fill(two, *(terminal.literal(word, i) for i in (x, y, z)))
            ok = step.target.accepts(word+aux)
            assert ok == p.accepts(word)
            expected.append([mask, word, two, values, aux, ok])
    observed = replay(f'import {MODULE}', ['  PositiveBank.Orientation.probe'], 1)
    assert json.dumps(expected) == json.dumps(observed)
    return len(expected)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required for complete terminal checks')
    memory = limit_memory(1450)
    inputs = ('research/positive_bank/terminal.py', 'research/positive_bank/verify_terminal.py',
              'tests/test_terminal_orientation.py')
    with checked_build(ROOT, modules=('TerminalCost',), inputs=inputs, receipts=(BASE,),
                       local_roots=(HERE, ROOT/'research/exact_one_reverse', ROOT/'research/nae_reverse',
                                    ROOT/'research/triples'),
                       namespace=MODULE, generated='import TerminalCost\n',
                       declarations=DECLARATIONS) as (replay, metadata):
        samples = compare(replay)
        counts = census()
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(TerminalTests)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not result.wasSuccessful() or result.testsRun != 4:
            raise RuntimeError('incomplete terminal checks')
    report = dict(successful=True, scope='Two four-row, five-helper templates for three-literal SAT. '
                  'Lean checks the indexed block witnesses, exact split budget and size floor. '
                  'Physical Python numbering and composition are tested on finite inputs.',
                  local_profiles=samples, split_census={str(k): [counts[k, j] for j in range(3)]
                                                       for k in (3, 6)},
                  tests_run=result.testsRun, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
