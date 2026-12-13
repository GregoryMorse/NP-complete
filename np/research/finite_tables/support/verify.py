"""Audit semijoin closure, forest witnesses and registered table inputs."""

from collections import Counter
from itertools import product
import json
from pathlib import Path
import unittest

from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import decode_with_tag, encode_with_tag
from np.registry import registry
from np.research.finite_tables.support import routes
from np.research.lean_checked_replay import checked_build
from np.routing import build_path, route_registry
from np.testing.fixtures import boundary_examples
from np.tests.test_clause_tables import inventory
from np.tests.test_table_support import TableSupportTests, forest_census, nontrivial, profiles, sources

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MODULE = 'AuditedTableSupport'
RECEIPT = 'results/table-support-lean.json'
INPUTS = (
    'research/finite_tables/support/routes.py', 'research/finite_tables/support/verify.py',
    'research/finite_tables/star_tables.py', 'research/finite_tables/compiled/routes.py',
    'tests/test_table_support.py', 'tests/test_layered_maps.py', 'research/layered_maps/routes.py',
    'research/bijective_context.py',
    'tests/test_clause_tables.py', 'tests/test_subset_choices.py', 'research/local_clause_graphs/check_prefix_rows.py',
    'research/lean_route_build.py', 'research/graph_deletion/lean_replay.py',
    'research/graph_deletion/verify_fan.py', 'optimality/memory.py', 'reductions.py', 'routing.py',
    'registry.py', 'model.py', 'graphs.py', 'classic.py', 'classic_sizes.py', 'formulas.py',
    'testing/fixtures.py', 'lab.py', 'routes.json', 'reductions.json', 'reduction_formulas.json',
    *(p.relative_to(ROOT).as_posix() for p in sorted((ROOT/'fixtures').glob('*.json'))),
    *(p.relative_to(ROOT).as_posix() for folder in ('transforms', 'encodings', 'families')
      for p in sorted((ROOT/folder).glob('*.py'))),
)
DECLARATIONS = tuple('TableSupport.' + name for name in (
    'Network.trans Network.step Network.smaller Network.mono Network.upper Network.keep '
    'Network.decreases Network.fixed Network.reachable Network.least Network.stable '
    'agrees computed contained supported simple lookup preserve present dom_mono keep_domains '
    'fits_iff row_injective full_iff active_mono semantics normalized liveLegal typed binary '
    'exactMap finite bounded missing restore supportedValue rejection binaryScopes forced '
    'concatenated realize localMinimum charge attained minimum binaryMinimum scheduleMinimum '
    'liftNorm liftBinary liftTyped tagValid tagMap paid twoChoices strictMinimum '
    'overWord overDomain compatibleRow extend complete valuesComplete Alternative.size '
    'Alternative.keyLaw Alternative.containsValues Alternative.containsRows Alternative.separates '
    'Alternative.minimumCost Alternative.binaryCost Alternative.divisionCost '
    'tagFinite tagBinary Programs.decision Programs.plainCount Programs.doubleCount '
    'intoBinary intoFinite both afterCNF sat threeSat graph lists pins fromFinite fromBinary '
    'binaryLayout finiteLayout'
).split())


def call(p):
    rows = ','.join(f'({list(scope)},{list(map(list, table))})' for scope, table in p.tables)
    return f'  TableSupport.probe ({list(map(list, p.domains))},[{rows}])'


def image(p):
    return [p.domains, p.tables, routes.vector(p)]


def compare(replay, roster):
    inputs = list(profiles())
    stats = Counter()
    for source, p in nontrivial():
        for row in roster:
            if row['source'] == source:
                r = build_path(source, row['prefix']+row['suffix'], p)
                inputs.append(r.target)
                stats['composed'] += 1
    samples = replay(f'import {MODULE}', [call(p) for p in inputs], 8)
    for p, (live, view, words, extra, tagged) in zip(inputs, samples, strict=True):
        xs = sources(p)
        layout = routes.plan(p)
        r = routes.build(p)
        t = routes.build(p, contract='strict_division')
        assert [live, view, extra] == json.loads(json.dumps([layout.live, image(r.target), image(t.target)])), p
        pairs = [[x, [r.encode(x), r.decode(r.encode(x))]] for x in xs]
        assert sorted(words) == sorted(json.loads(json.dumps(pairs)))
        for x, k in product(xs, range(2)):
            y = encode_with_tag(t, x, k)
            assert decode_with_tag(t, y) == (x, k)
        tags = [[x, [k, [encode_with_tag(t, x, k), [x, k]]]] for x, k in product(xs, range(2))]
        assert sorted(tagged) == sorted(json.loads(json.dumps(tags))), p
        stats['profiles'] += 1
        stats['negative'] += not xs
        stats['shorter'] += routes.vector(r.target) != routes.vector(p)
        stats['round_trips'] += len(words)+len(tagged)
        stats['removed_values'] += routes.vector(p)[1]-routes.vector(r.target)[1]
        stats['removed_tuples'] += routes.vector(p)[4]-routes.vector(r.target)[4]
    return dict(stats)


def check_prefixes(roster):
    stats = Counter()
    for ok in (False, True):
        inputs = boundary_examples(ok)
        for row in roster:
            src = inputs[row['source']]
            original = set(oracle_models(src))
            assert len(original) == int(ok)
            prefix = build_path(row['source'], row['prefix']+row['suffix'], src)
            assert prefix.target_id == row['target']
            for mode in routes.CONTRACTS:
                r = routes.through_prefix(prefix, contract=mode)
                assert (r.source_id, r.target_id) == (row['source'], row['target'])
                actual = inventory(r, original, mode == 'strict_division')
                stats['complete_inventories'] += 1
                stats[mode+'_'+('positive' if ok else 'negative')] += 1
                stats[mode+'_words'] += len(actual)
    return dict(stats)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required for complete table checks')
    memory = limit_memory(1500)
    roster = list(routes.consumers(registry(), route_registry()))
    diagonal = list(routes.identities(registry()))
    all_rows = roster+diagonal
    assert len({(row['source'], row['target']) for row in all_rows}) == len(all_rows) == 100
    with checked_build(ROOT, modules=('SupportProbe', 'SupportEquivalent'), inputs=INPUTS, receipts=(),
                       local_roots=(HERE, HERE.parent/'compiled', ROOT/'research/subset_choices',
                                    ROOT/'research/color_tables'), namespace=MODULE,
                       generated='import SupportProbe\nimport SupportEquivalent\n',
                       declarations=DECLARATIONS) as (replay, metadata):
        comparison = compare(replay, all_rows)
        print(comparison, flush=True)
        checks = check_prefixes(roster)
        same = check_prefixes(diagonal)
        print(checks, same, flush=True)
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(TableSupportTests)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not result.wasSuccessful() or result.testsRun != 7:
            raise RuntimeError('incomplete table checks')
    report = dict(successful=True, scope='Semijoins and support-preserving positive-table blocks '
                  'after registered table prefixes. On satisfiable binary forests, assignment '
                  'equivalence suffices with the same edge scopes. Strict tags are disjoint. '
                  'Same-problem inputs use direct identity prefixes. Python replay is finite.',
                  census=forest_census(), registered_consumers=roster, prefixes=checks,
                  identity_inputs=diagonal, identities=same, replay=comparison,
                  tests_run=result.testsRun, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
