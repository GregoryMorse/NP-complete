"""Audit the rank-sensitive Steiner compiler, its size bounds and ordinary masks."""

from collections import Counter
from itertools import product
import json
from pathlib import Path
import unittest

from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import decode_with_tag, encode_with_tag
from np.registry import registry
from np.research.steiner.rank import routes
from np.research.lean_checked_replay import checked_build
from np.routing import build_path, route_registry
from np.testing.fixtures import boundary_examples
from np.tests.test_steiner_rank import SteinerRankTests, census, inventory, profiles, sources

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MODULE = 'AuditedSteinerRank'
RECEIPT = 'results/steiner-rank-lean.json'
INPUTS = (
    'research/steiner/rank/routes.py', 'research/steiner/rank/verify.py',
    'research/steiner/compact.py', 'research/bijective_context.py', 'tests/test_steiner_rank.py',
    'research/lean_route_build.py', 'research/graph_deletion/lean_replay.py',
    'research/graph_deletion/verify_fan.py', 'optimality/memory.py', 'reductions.py', 'routing.py',
    'registry.py', 'model.py', 'graphs.py', 'classic.py', 'classic_sizes.py', 'formulas.py',
    'testing/fixtures.py', 'lab.py', 'routes.json', 'reductions.json', 'reduction_formulas.json',
    *(p.relative_to(ROOT).as_posix() for p in sorted((ROOT/'fixtures').glob('*.json'))),
    *(p.relative_to(ROOT).as_posix() for folder in ('transforms', 'encodings', 'families')
      for p in sorted((ROOT/folder).glob('*.py'))),
)
DECLARATIONS = tuple('CoverRank.' + name for name in """
maxBound rankBound sizeLe rankLe maximal total degreeLe localCharge charge tight forward backward
exactReduction found fullValid supported singleton unitsValid projectValid decision Family.mem Family.firstSize
Family.tailBound Family.rankEq Family.one Family.partition Family.yes Family.allEdges Family.no Family.on
Family.touches Family.reach Family.degrees Family.incidenceTotal Family.rootTotal Family.spanning
Family.affordable Family.outside impliesDecision budgetFloor decisionMin allSources onto slotCount cheapImage
rigid tagMinimum exactMinimum firstSize nextSize rankPad validPad splitPad doubled volume tape tapePad tagCost
fits widthFloor payloadFloor none isolated noTree extendDecision extendAccounts solve exactPath twice through
decisionPath exactCount twiceCount
""".split())


def call(p):
    rows = json.dumps(p.sets)
    return f'  CoverRank.probe (NPFormal.ExactCoverRouteProbes.fromRows {p.universe} {rows})'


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
            data = {k: v for k, v in q.parameters.items() if isinstance(v, int)}
            data.update(edges=q.graph.edges, terminals=q.terminals, weights=q.weights)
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
                assert (r.source_id, r.target_id) == (row['source'], row['target'])
                actual = inventory(r, original, mode)
                stats['complete_inventories'] += 1
                stats[mode+'_'+('positive' if ok else 'negative')] += 1
                stats[mode+'_words'] += len(actual)
    return dict(stats)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required for complete rank checks')
    memory = limit_memory(1500)
    roster = list(routes.consumers(registry(), route_registry()))
    assert len(roster) == len({row['source'] for row in roster}) == 49
    with checked_build(ROOT, modules=('RankProbe',), inputs=INPUTS, receipts=(),
                       local_roots=(HERE, HERE.parent), namespace=MODULE, generated='import RankProbe\n',
                       declarations=DECLARATIONS) as (replay, metadata):
        comparison = compare(replay)
        print(comparison, flush=True)
        checks = check_prefixes(roster)
        print(checks, flush=True)
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(SteinerRankTests)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not result.wasSuccessful() or result.testsRun != 6:
            raise RuntimeError('incomplete Steiner rank checks')
    report = dict(successful=True, scope='Fixed incidence graph after a bijective prefix, '
                  'root costs equal to row size. Uniform penalty, budget, independent tag choices '
                  'and divisor indexed by universe size and rank. Sparse rejection. Python replay finite.',
                  census=census(), registered_consumers=roster, prefixes=checks, replay=comparison,
                  tests_run=result.testsRun, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
