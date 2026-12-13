"""Audit the signed NAE compiler, its size bounds and ordinary masks."""

from collections import Counter
from itertools import product
import json
from pathlib import Path
import unittest

from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import decode_with_tag, encode_with_tag
from np.registry import registry
from np.research.nae_reverse.fibers import routes
from np.research.lean_checked_replay import checked_build
from np.routing import build_path, route_registry
from np.testing.fixtures import boundary_examples
from np.tests.test_nae_fibers import NaeFiberTests, census, inventory, profiles, sources

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MODULE = 'AuditedNaeFibers'
RECEIPT = 'results/nae-fibers-lean.json'
INPUTS = (
    'research/nae_reverse/fibers/routes.py', 'research/nae_reverse/fibers/verify.py',
    'research/nae_reverse/compact.py', 'research/bijective_context.py', 'tests/test_nae_fibers.py',
    'research/lean_route_build.py', 'research/graph_deletion/lean_replay.py',
    'research/graph_deletion/verify_fan.py', 'optimality/memory.py', 'reductions.py', 'routing.py',
    'registry.py', 'model.py', 'graphs.py', 'classic.py', 'classic_sizes.py', 'formulas.py',
    'testing/fixtures.py', 'lab.py', 'routes.json', 'reductions.json', 'reduction_formulas.json',
    *(p.relative_to(ROOT).as_posix() for p in sorted((ROOT/'fixtures').glob('*.json'))),
    *(p.relative_to(ROOT).as_posix() for folder in ('transforms', 'encodings', 'families')
      for p in sorted((ROOT/folder).glob('*.py'))),
)
DECLARATIONS = tuple('NaeFibers.' + name for name in """
keyRange checked sorted swap12 swap23 separate literalBits maskBits choice classes responseBit inClass
rowClass omitted twoStates decisionBound combinedBit relation uniformBound fiberPos wideWant projectWide
blockBound attained sizes priceOK priceMin bankMin twice flipInput flipResponse flipCount pinned rawMultiplier
Split.subLinks Split.subEmit Split.linkLaw Split.soundLinks Split.soundPart Split.soundEmit Split.size
Split.safe Split.push Split.pull Split.decision Split.decisionSize Split.through Split.decideThrough
Split.normalizedCount Split.rawCount measure deadLower minCost bankOK sumRows member
""".split()) + tuple('NPFormal.' + name for name in """
NaeTape.relative_preserves NaeTape.tape_iff NaeEmission.pack_semantics NaeWitnesses.build_tag
NaeWitnesses.build_decode NaeWitnesses.recover_word NaeWitnesses.normalized NaeWitnesses.counted
NaeWitnesses.normalizedThree NaeWitnesses.countedThree NaeSizes.parameters NaeSizes.raw_factor
""".split())


def call(p):
    def clause(c):
        return '[' + ','.join(f'⟨{abs(a)-1},{str(a > 0).lower()}⟩' for a in c) + ']'
    return f'  NaeFibers.probe ⟨{p.nvars},[{",".join(map(clause, p.clauses))}]⟩'


def compare(replay):
    inputs = list(profiles())
    stats = Counter()
    samples = replay(f'import {MODULE}', [call(p) for p in inputs], 16)
    for p, sample in zip(inputs, samples, strict=True):
        xs = sources(p)
        stats['profiles'] += 1
        stats['negative'] += not xs
        for mode, (layout, words) in zip(routes.CONTRACTS, sample, strict=True):
            r = routes.build(p, contract=mode)
            q = r.target
            data = (q.nvars, [[(abs(x), x > 0) for x in c] for c in q.clauses])
            assert layout == json.loads(json.dumps(data)), (p, mode, layout)
            if mode != 'strict_division':
                pairs = [[x, [r.encode(x), r.decode(r.encode(x))]] for x in xs]
            else:
                pairs = []
                for x, t in product(xs, range(2)):
                    y = encode_with_tag(r, x, t)
                    pairs.append([x, [t, [y, decode_with_tag(r, y)]]])
            assert sorted(words) == sorted(json.loads(json.dumps(pairs))), (p, mode)
            stats['layouts'] += 1
            stats['round_trips'] += len(pairs)
    return dict(stats)


def check_prefixes(roster):
    stats = Counter()
    for ok in (False, True):
        inputs = boundary_examples(ok)
        for row in roster:
            src = inputs[row['source']]
            original = set(oracle_models(src))
            assert len(original) == int(ok)
            prefix = build_path(row['source'], row['prefix'], src)
            for mode in routes.CONTRACTS:
                r = routes.through_prefix(prefix, contract=mode)
                target = routes.PINNED if mode == 'exact' else row['target']
                assert (r.source_id, r.target_id) == (row['source'], target)
                stats['normalized_inventories'] += mode == 'exact'
                actual = inventory(r, original, mode)
                stats['complete_inventories'] += 1
                stats[mode+'_'+('positive' if ok else 'negative')] += 1
                stats[mode+'_words'] += len(actual)
    return dict(stats)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required for complete NAE checks')
    memory = limit_memory(1750)
    roster = list(routes.raw_consumers(registry(), route_registry()))
    assert len(roster) == len({row['source'] for row in roster}) == 48
    with checked_build(ROOT, modules=('FiberProbe', 'FiberPhase'), inputs=INPUTS, receipts=(),
                       local_roots=(HERE, HERE.parent, ROOT/'research/triples'), namespace=MODULE, generated='import FiberProbe\nimport FiberPhase\n',
                       declarations=DECLARATIONS) as (replay, metadata):
        comparison = compare(replay)
        print(comparison, flush=True)
        checks = check_prefixes(roster)
        print(checks, flush=True)
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(NaeFiberTests)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not result.wasSuccessful() or result.testsRun != 6:
            raise RuntimeError('incomplete NAE fiber checks')
    report = dict(successful=True, scope='Signed NAE with one phase and private clause blocks. '
                  'The first k-3 steps of long clauses are fixed. Any positive uniform terminal '
                  'multiplicity is allowed. Only normalized targets are exact. Python replay finite.',
                  census=census(), raw_consumers=roster, labelled=checks, replay=comparison,
                  tests_run=result.testsRun, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
