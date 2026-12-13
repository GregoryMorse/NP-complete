"""Check the all-width NAE obstruction and replay ordinary signed literal counts."""

from collections import Counter
import json
from pathlib import Path
import unittest

from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build
from np.tests.test_nae_width import NaeWidthTests, census, fibers, profiles

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MODULE = 'AuditedNaeWidth'
RECEIPT = 'results/nae-width-lean.json'
INPUTS = (
    'research/nae_reverse/width/verify.py', 'research/nae_reverse/fibers/routes.py',
    'research/nae_reverse/compact.py', 'research/bijective_context.py', 'tests/test_nae_width.py',
    'research/lean_route_build.py', 'research/graph_deletion/lean_replay.py',
    'research/graph_deletion/verify_fan.py', 'optimality/memory.py', 'reductions.py', 'routing.py',
    'model.py', 'graphs.py', 'classic.py', 'classic_sizes.py', 'formulas.py', 'lab.py',
    *(p.relative_to(ROOT).as_posix() for folder in ('transforms', 'encodings', 'families')
      for p in sorted((ROOT/folder).glob('*.py'))),
)
DECLARATIONS = tuple('NaeWidth.' + name for name in """
pairLocal localLaw peak collide direction fresh inhabited choosePair dominate reverse minimum edgeLaw
fill lowerLaw arbitrarySignals invInv literalSigned flipAtom flipAccept flipCount mixedPin mixedInv
phases pinned raw member size points sharpSound sharpCount
""".split())


def call(k, q):
    def atom(x):
        neg = str(x < 0).lower()
        i = abs(x)-1
        if i <= k:
            return f'.port {i} {neg}'
        return f'NaeWidth.literal {i-k-1} {neg}'

    triples = ','.join('(' + ','.join(map(atom, t)) + ')' for t in q.clauses)
    return f'  NaeWidth.probe {k} {q.nvars-k-1} [{triples}]'


def compare(replay):
    inputs = list(profiles())
    calls = [call(k, q) for k, q in inputs]
    samples = replay(f'import {MODULE}', calls, 8)
    stats = Counter()
    for (k, q), sample in zip(inputs, samples, strict=True):
        expected = fibers(k, q)
        assert sample == expected, (k, q, sample, expected)
        stats['profiles'] += 1
        stats['full_words'] += 1 << q.nvars
        stats['boundary_fibers'] += 2 << k
        stats['accepted'] += sum(map(sum, expected))
    return dict(stats)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required for complete boundary checks')
    memory = limit_memory(1500)
    with checked_build(ROOT, modules=('WidthProbe',), inputs=INPUTS, receipts=(),
                       local_roots=(HERE,), namespace=MODULE, generated='import WidthProbe\n',
                       declarations=DECLARATIONS) as (replay, metadata):
        comparison = compare(replay)
        print(comparison, flush=True)
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(NaeWidthTests)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not result.wasSuccessful() or result.testsRun != 3:
            raise RuntimeError('incomplete NAE width checks')
    report = dict(successful=True, scope='At least k+1 signed triples for every uniform isolated '
                  'OR of k distinct retained inputs and one reference, k >= 3. Attainment for '
                  'arbitrary private alphabets. No ordinary Boolean upper bound claimed.',
                  four=census(4), replay=comparison, tests_run=result.testsRun,
                  memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
