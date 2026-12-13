"""Audit the local choice compiler, its ordinary witnesses and four destinations."""

from collections import Counter
from itertools import product
import json
from pathlib import Path
import unittest

from np.classic import normalized_clauses
from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.registry import registry
from np.research.lean_checked_replay import checked_build
from np.research.subset_choices import routes
from np.routing import build_path, route_registry
from np.testing.fixtures import boundary_examples
from np.tests.test_subset_choices import ChoiceTests, examples, models, sources, variants

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULE = 'AuditedSubsetChoices'
RECEIPT = 'results/subset-choices-lean.json'
INPUTS = (
    'research/subset_choices/routes.py', 'research/subset_choices/verify.py',
    'tests/test_subset_choices.py', 'research/local_clause_graphs/check_prefix_rows.py',
    'research/bijective_context.py',
    'research/lean_route_build.py', 'research/graph_deletion/lean_replay.py',
    'research/graph_deletion/verify_fan.py',
    'optimality/memory.py', 'reductions.py', 'routing.py', 'registry.py', 'model.py', 'graphs.py',
    'classic.py', 'classic_sizes.py', 'formulas.py', 'testing/fixtures.py', 'lab.py',
    'routes.json', 'reductions.json', 'reduction_formulas.json',
    *(p.relative_to(ROOT).as_posix() for p in sorted((ROOT/'fixtures').glob('*.json'))),
    *(p.relative_to(ROOT).as_posix() for folder in ('transforms', 'encodings', 'families')
      for p in sorted((ROOT/folder).glob('*.py'))),
)
DECLARATIONS = tuple('SubsetChoices.' + name for name in (
    'Plan.ids Plan.within Plan.restore Plan.sections Plan.legal_iff Plan.witnesses '
    'Plan.diagonalSum Plan.total Plan.edges sat_iff accepts_iff legal_iff extend recover '
    'uniquePicks live forward back decision plain twice pin_inj pinTally rowCost order edges emitted '
    'competingNodes competingEdges accumulate decisionMinimum localMinimum exactMinimum '
    'tagMinimum plusTag strictMinimum oneExtra internalCost noUnit duplicateUnit '
    'graph packing coverVector cliqueVector packingVector viaDecision viaExact viaStrict exactCount '
    'doubleCount Plan.clonePicks Plan.cloneSizes unitWitnesses unitVector unitDominates'
).split())


def call(p):
    def clause(c):
        return '[' + ','.join(f'⟨{abs(a)-1},{str(a > 0).lower()}⟩' for a in c) + ']'
    return f'  SubsetChoices.probe ⟨{p.nvars},[{",".join(map(clause, p.clauses))}]⟩'


def compare(replay):
    inputs = list(examples())
    stats = Counter()
    samples = replay(f'import {MODULE}', [call(p) for p in inputs], 16)
    for p, sample in zip(inputs, samples, strict=True):
        xs = sources(p)
        stats['profiles'] += 1
        stats['negative'] += not xs
        # The standalone cloning lemma has no dead-input shortcut.
        units = {} if () in normalized_clauses(p) else {k: (g, y) for k, g, y in sample[6]}
        for mode, unit in variants(p):
            if unit is None:
                i = 2*routes.CONTRACTS.index(mode)
                graph, words = sample[i:i+2]
            else:
                graph, words = units.pop(unit)
                stats['unit_layouts'] += 1
            r = routes.build(p, contract=mode, unit=unit)
            q = r.target
            assert graph == [q.graph.nvertices, q.threshold, list(map(list, q.graph.edges))], p
            if mode == 'strict_division':
                pairs = []
                for x, t in product(xs, range(2)):
                    y = encode_with_tag(r, x, t)
                    pairs.append([x, [t, [y, decode_with_tag(r, y)]]])
            else:
                pairs = [[x, [r.encode(x), r.decode(r.encode(x))]] for x in xs]
            assert sorted(words) == sorted(json.loads(json.dumps(pairs))), (p, mode)
            stats['layouts'] += 1
            stats['round_trips'] += len(pairs)
        assert not units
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
                r = routes.through_prefix(prefix, row['target'], contract=mode)
                assert (r.source_id, r.target_id) == (row['source'], row['target'])
                assert r.predicted_size == r.target.size
                actual = set(models(r.target, prefix.target, mode))
                assert bool(actual) == ok
                assert all(r.target.accepts(y) for y in actual)
                if mode == 'decision':
                    assert set(map(r.decode, actual)) == original
                    assert all(r.encode(x) in actual for x in original)
                    stats['decision_overcounts'] += len(actual) > len(original)
                else:
                    d = count_factor(r)
                    assert d == 1+int(mode == 'strict_division')
                    assert recover_count(r, len(actual)) == len(original)
                    pairs = set(product(original, range(d)))
                    assert {encode_with_tag(r, w, t) for w, t in pairs} == actual
                    assert {decode_with_tag(r, y) for y in actual} == pairs
                stats['complete_inventories'] += 1
                stats[mode+'_'+('positive' if ok else 'negative')] += 1
                stats[mode+'_words'] += len(actual)
    return dict(stats)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required for complete choice checks')
    memory = limit_memory(1480)
    roster = list(routes.consumers(registry(), route_registry()))
    assert roster and len(roster) == len({row['id'] for row in roster})
    with checked_build(ROOT, modules=('ChoiceProbe',), inputs=INPUTS, receipts=(),
                       local_roots=(HERE,), namespace=MODULE, generated='import ChoiceProbe\n',
                       declarations=DECLARATIONS) as (replay, metadata):
        comparison = compare(replay)
        print(comparison, flush=True)
        profiles = check_prefixes(roster)
        print(profiles, flush=True)
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(ChoiceTests)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not result.wasSuccessful() or result.testsRun != 5:
            raise RuntimeError('incomplete subset checks')
    report = dict(successful=True, scope='Retain Boolean pairs, per-clause cliques, and partial '
                  'assignment conflicts. Exact and decision compare local OR covers. Strict division '
                  'allows positive local multiplicities or an independent maximum-set tag component. '
                  'Compare vertices and conflicts, and only vertices for the complement adapter. '
                  'Python correspondence is finite.',
                  registered_consumers=roster, prefixes=profiles, replay=comparison,
                  tests_run=result.testsRun, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
