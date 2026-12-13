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
from np.tests.test_clique_choices import CliqueChoiceTests, check_cube_weights, wide_examples
from np.tests.test_subset_choices import ChoiceTests, examples, models, sources, variants

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULE = 'AuditedSubsetChoices'
RECEIPT = 'results/subset-choices-lean.json'
INPUTS = (
    'research/subset_choices/routes.py', 'research/subset_choices/verify.py',
    'tests/test_clique_choices.py', 'tests/test_subset_choices.py', 'research/local_clause_graphs/check_prefix_rows.py',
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
    'doubleCount Plan.clonePicks Plan.copyMass Plan.cloneSizes copiedWitnesses rowPins singleTag '
    'doubleWitnesses copyVector doubleVector unitWitnesses unitVector unitDominates '
    'CliqueCost.countPairs CliqueCost.weight CliqueCost.fromUniform CliqueCost.fromSupport '
    'CliqueCost.localBound CliqueCost.attained CliqueCost.localOptimal CliqueCost.width_le '
    'CliqueCost.balance CliqueCost.compare CliqueCost.minimum CliqueCost.plainCost '
    'CliqueCost.decisionMinimum CliqueCost.exactMinimum CliqueCost.copyCost '
    'CliqueCost.uniformMinimum CliqueCost.internal CliqueCost.external CliqueCost.freeCost '
    'CliqueCost.doubleCost CliqueCost.capacity CliqueCost.increasing CliqueCost.narrower '
    'CliqueCost.narrowest CliqueCost.shortWins CliqueCost.three CliqueCost.four CliqueCost.wide '
    'CliqueCost.planProof CliqueCost.endpoints CliqueCost.coverInternal CliqueCost.coverExternal '
    'CliqueCost.minimize CliqueCost.rawEquiv CliqueCost.selectedEquiv CliqueCost.strict '
    'CliqueCost.coordinates CliqueCost.internalMinimum CliqueCost.externalMinimum '
    'CliqueCost.contradictionCase CliqueCost.plainMinimum CliqueCost.routeCount'
).split())


def call(p, name='probe'):
    def clause(c):
        return '[' + ','.join(f'⟨{abs(a)-1},{str(a > 0).lower()}⟩' for a in c) + ']'
    return f'  SubsetChoices.{name} ⟨{p.nvars},[{",".join(map(clause, p.clauses))}]⟩'


def compare_clique(p, sample, stats):
    xs = sources(p)
    options = routes.clique_frontier(p)
    graph, words, first, last = sample
    stats['clique_inputs'] += 1
    stats['clique_tradeoffs'] += len(options) == 2
    for contract, b, fields in (('exact', False, [None, graph, words]),
                                 ('strict_division', False, first), ('strict_division', True, last)):
        k, view, expected = fields
        r = routes.build(p, 'clique', source_id='sat', contract=contract, edges_first=b)
        g = r.target.graph
        assert view == [g.nvertices, r.target.threshold, list(map(list, g.edges))], p
        if contract == 'exact':
            pairs = [[x, [r.encode(x), r.decode(r.encode(x))]] for x in xs]
        else:
            assert k == r.metadata['clone'] == options[-1 if b else 0]
            pairs = []
            for x, t in product(xs, range(2)):
                y = encode_with_tag(r, x, t)
                pairs.append([x, [t, [y, decode_with_tag(r, y)]]])
        assert sorted(expected) == sorted(json.loads(json.dumps(pairs))), (p, contract, b)
        stats['clique_layouts'] += 1
        stats['clique_round_trips'] += len(pairs)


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
        compare_clique(p, sample[7], stats)
    direct = list(wide_examples())
    tests = replay(f'import {MODULE}', [call(p, 'cliqueProbe') for p in direct], 4)
    for p, sample in zip(direct, tests, strict=True):
        compare_clique(p, sample, stats)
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
                actual = set(models(r.target, prefix.target, mode, (r.metadata or {}).get('clone')))
                assert bool(actual) == ok
                assert all(r.target.accepts(y) for y in actual)
                if mode == 'decision' and row['target'] != 'clique':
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
                if row['target'] == 'clique' and mode == 'strict_division':
                    other = routes.through_prefix(prefix, 'clique', contract=mode, edges_first=True)
                    ys = set(models(other.target, prefix.target, mode, other.metadata['clone']))
                    assert recover_count(other, len(ys)) == len(original)
                    assert {encode_with_tag(other, w, t) for w, t in pairs} == ys
                    assert {decode_with_tag(other, y) for y in ys} == pairs
                    stats['clique_edge_first'] += 1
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
        suite = unittest.TestSuite(unittest.defaultTestLoader.loadTestsFromTestCase(t)
                                   for t in (ChoiceTests, CliqueChoiceTests))
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not result.wasSuccessful() or result.testsRun != 11:
            raise RuntimeError('incomplete subset checks')
    report = dict(successful=True, scope='Retain Boolean pairs, per-clause cliques, and partial '
                  'assignment conflicts. Exact and decision compare local OR covers. Strict division '
                  'allows positive local multiplicities or an independent maximum-set tag component. '
                  'Clique directly minimizes vertices and compatibility edges. For strict Clique '
                  'use the shortest clause or a free pair. Python correspondence is finite.',
                  weights=check_cube_weights(),
                  registered_consumers=roster, prefixes=profiles, replay=comparison,
                  tests_run=result.testsRun, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
