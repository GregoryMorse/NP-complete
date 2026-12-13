"""Audit the three-port Exact Cover compiler, its size bounds and ordinary masks."""

from collections import Counter
from itertools import product
import json
from pathlib import Path
import unittest

from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import decode_with_tag, encode_with_tag
from np.registry import registry
from np.research.exact_cover_columns.tiles import routes
from np.research.lean_checked_replay import checked_build
from np.routing import build_path, route_registry
from np.testing.fixtures import boundary_examples
from np.tests.test_cover_tiles import CoverTileTests, census, inventory, profiles, sources

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MODULE = 'AuditedCoverTiles'
RECEIPT = 'results/cover-tiles-lean.json'
INPUTS = (
    'research/exact_cover_columns/tiles/routes.py', 'research/exact_cover_columns/tiles/verify.py',
    'research/bijective_context.py', 'tests/test_cover_tiles.py',
    'research/lean_route_build.py', 'research/graph_deletion/lean_replay.py',
    'research/graph_deletion/verify_fan.py', 'optimality/memory.py', 'reductions.py', 'routing.py',
    'registry.py', 'model.py', 'graphs.py', 'classic.py', 'classic_sizes.py', 'formulas.py',
    'testing/fixtures.py', 'lab.py', 'routes.json', 'reductions.json', 'reduction_formulas.json',
    *(p.relative_to(ROOT).as_posix() for p in sorted((ROOT/'fixtures').glob('*.json'))),
    *(p.relative_to(ROOT).as_posix() for folder in ('transforms', 'encodings', 'families')
      for p in sorted((ROOT/folder).glob('*.py'))),
)
DECLARATIONS = tuple('CoverTiles.' + name for name in """
readPort wordSize five four localCodec portSmall blockClean atIndex ports first tail endBit complete restore
decision plain doubled singleCount addOne join Projection.noAll Projection.extra complement affine addCount
localClosed normalized trueClauses codeSize makeClean makeCodec markersClean markersOK allClean sound small
exhaust calcFour second Projection.fourth Projection.triple Projection.fork Projection.decisionRows
Projection.noPure Projection.noStar Projection.noFork Projection.exactRows support filtered actual entries
appendOK appendGood fits_iff fits_append nine lower layout attained aggregate minimum countWitness countZero
Projection.live Projection.needed Projection.missing forkLaw starLaw forkTruth starTruth forkShape starShape
starUnique admissible member deadLower liveMinimum noWord solve exactReduction twice through decisionPath
exactCount twiceCount parity flip binaryLower unitLower binaryStrict Projection.two Projection.spare
Projection.sparsePair Projection.detach Projection.back Projection.taken Projection.removeCount Projection.empty
Projection.trim Projection.oneB Projection.atMostTwo Projection.strictRows Projection.strictExtra
""".split())


def call(p):
    def clause(c):
        return '[' + ','.join(f'⟨{abs(a)-1},{str(a > 0).lower()}⟩' for a in c) + ']'
    return f'  CoverTiles.probe ⟨⟨{p.nvars},[{",".join(map(clause, p.clauses))}]⟩,by decide⟩'


def compare(replay):
    inputs = list(profiles())
    stats = Counter()
    samples = replay(f'import {MODULE}', [call(p) for p in inputs], 16)
    for p, sample in zip(inputs, samples, strict=True):
        xs = sources(p)
        stats['profiles'] += 1
        stats['negative'] += not xs
        for mode, ((vector, rows), words) in zip(routes.CONTRACTS, sample, strict=True):
            r = routes.build(p, contract=mode)
            q = r.target
            assert tuple(map(tuple, rows)) == q.sets and vector == [q.size.sets, q.universe, q.size.incidences]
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
                assert (r.source_id, r.target_id) == (row['source'], row['target'])
                actual = inventory(r, original, mode)
                stats['complete_inventories'] += 1
                stats[mode+'_'+('positive' if ok else 'negative')] += 1
                stats[mode+'_words'] += len(actual)
    return dict(stats)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required for complete tile checks')
    memory = limit_memory(1500)
    roster = list(routes.consumers(registry(), route_registry()))
    assert len(roster) == len({row['source'] for row in roster}) == 47
    with checked_build(ROOT, modules=('TileProbe',), inputs=INPUTS, receipts=(),
                       local_roots=(HERE,), namespace=MODULE, generated='import TileProbe\n',
                       declarations=DECLARATIONS) as (replay, metadata):
        comparison = compare(replay)
        print(comparison, flush=True)
        checks = check_prefixes(roster)
        print(checks, flush=True)
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(CoverTileTests)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not result.wasSuccessful() or result.testsRun != 6:
            raise RuntimeError('incomplete cover tile checks')
    report = dict(successful=True, scope='Private clause rows after a fixed exact 3SAT prefix. '
                  'Split tests on three distinguished ports with additional columns of degree at least '
                  'three. Independent local multiplicities or a detached tag. Python correspondence finite.',
                  census=census(), registered_consumers=roster, prefixes=checks, replay=comparison,
                  tests_run=result.testsRun, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
