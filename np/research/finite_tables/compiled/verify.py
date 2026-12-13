"""Check the signed clause compiler from local minima through ordinary table witnesses."""

from collections import Counter
from itertools import product
import json
from pathlib import Path
import unittest

from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import decode_with_tag, encode_with_tag
from np.registry import registry
from np.research.finite_tables.compiled import routes
from np.research.lean_checked_replay import checked_build
from np.routing import build_path, route_registry
from np.testing.fixtures import boundary_examples
from np.tests.test_clause_tables import ClauseTableTests, census, inventory, profiles, sources, variants

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MODULE = 'AuditedClauseTables'
RECEIPT = 'results/clause-tables-lean.json'
INPUTS = (
    'research/finite_tables/compiled/routes.py', 'research/finite_tables/compiled/verify.py',
    'research/finite_tables/star_tables.py', 'research/bijective_context.py',
    'tests/test_clause_tables.py', 'tests/test_subset_choices.py', 'research/local_clause_graphs/check_prefix_rows.py',
    'research/lean_route_build.py', 'research/graph_deletion/lean_replay.py',
    'research/graph_deletion/verify_fan.py', 'optimality/memory.py', 'reductions.py', 'routing.py',
    'registry.py', 'model.py', 'graphs.py', 'classic.py', 'classic_sizes.py', 'formulas.py',
    'testing/fixtures.py', 'lab.py', 'routes.json', 'reductions.json', 'reduction_formulas.json',
    *(p.relative_to(ROOT).as_posix() for p in sorted((ROOT/'fixtures').glob('*.json'))),
    *(p.relative_to(ROOT).as_posix() for folder in ('transforms', 'encodings', 'families')
      for p in sorted((ROOT/folder).glob('*.py'))),
)
DECLARATIONS = tuple('ClauseTables.' + name for name in (
    'words_spec direct_shape miss direct_iff pair_mem tally port_shape view_hot port_iff wide split_sat '
    'Plan.arity Plan.normal Plan.write_left Plan.write_right Plan.values Plan.tables_iff Plan.legal '
    'Plan.pick Plan.pack Plan.unpack Plan.rawEquiv Plan.codec distribute flatten Plan.domains '
    'Plan.blockRows Plan.blockCells Plan.measured lower enoughOne different strictBlock monotone '
    'general baseMinimum boost boostSize cost_mono narrowest internal frontier trade noStar '
    'uniqueTag plainEquiv freeTag internalTag selectedTag strictEquiv finite binary finiteDouble '
    'binaryDouble finiteRoute binaryRoute exactRoutes strictRoutes fullScope forced oneCost directMinimum '
    'combine minimum strictMinimum'
).split())


def call(p):
    def clause(c):
        return '[' + ','.join(f'⟨{abs(a)-1},{str(a > 0).lower()}⟩' for a in c) + ']'
    return f'  ClauseTables.probe ⟨{p.nvars},[{",".join(map(clause, p.clauses))}]⟩'


def compare(replay):
    inputs = list(profiles())
    stats = Counter()
    samples = replay(f'import {MODULE}', [call(p) for p in inputs], 8)
    for p, sample in zip(inputs, samples, strict=True):
        xs = sources(p)
        stats['profiles'] += 1
        stats['negative'] += not xs
        for target, (chosen, plain, free, tagged) in zip(routes.CAP, sample, strict=True):
            assert chosen == routes.shortest(routes.split(p, target)[1])
            stats['tradeoffs'] += chosen is not None
            for mode, save, result in (('exact', False, plain), ('strict_division', False, free),
                                        ('strict_division', True, tagged)):
                (domains, tables, vector), words = result
                r = routes.build(p, target, contract=mode, save_variable=save)
                assert domains == list(map(list, r.target.domains))
                assert len(tables) == len(r.target.tables)
                for (indices, rows), (scope, tuples) in zip(tables, r.target.tables, strict=True):
                    assert tuple(indices) == scope and tuple(sorted(map(tuple, rows))) == tuples
                assert tuple(vector) == routes.vector(r.target)
                if mode == 'exact':
                    pairs = [[x, [r.encode(x), r.decode(r.encode(x))]] for x in xs]
                else:
                    assert r.metadata['clone'] == (chosen if save else None)
                    pairs = []
                    for x, t in product(xs, range(2)):
                        y = encode_with_tag(r, x, t)
                        pairs.append([x, [t, [y, decode_with_tag(r, y)]]])
                assert sorted(words) == sorted(json.loads(json.dumps(pairs))), (p, target, mode)
                stats['layouts'] += 1
                stats['round_trips'] += len(pairs)
                stats['tables'] += len(tables)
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
            for mode, save in variants():
                r = routes.through_prefix(prefix, row['target'], contract=mode, save_variable=save)
                assert (r.source_id, r.target_id) == (row['source'], row['target'])
                actual = inventory(r, original, mode == 'strict_division')
                if save:
                    stats['save_variable'] += 1
                else:
                    stats['complete_inventories'] += 1
                    stats[mode+'_'+('positive' if ok else 'negative')] += 1
                    stats[mode+'_words'] += len(actual)
    return dict(stats)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required for complete table checks')
    memory = limit_memory(1500)
    roster = list(routes.consumers(registry(), route_registry()))
    assert roster and len(roster) == len({row['id'] for row in roster})
    with checked_build(ROOT, modules=('TableProbe', 'TableDirectMinimum'), inputs=INPUTS, receipts=(),
                       local_roots=(HERE, ROOT/'research/subset_choices'), namespace=MODULE,
                       generated='import TableProbe\nimport TableDirectMinimum\n',
                       declarations=DECLARATIONS) as (replay, metadata):
        comparison = compare(replay)
        print(comparison, flush=True)
        checks = check_prefixes(roster)
        print(checks, flush=True)
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(ClauseTableTests)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not result.wasSuccessful() or result.testsRun != 6:
            raise RuntimeError('incomplete table checks')
    report = dict(successful=True, scope='Independent normalized clauses with retained ports. '
                  'No helpers for short clauses, one private star for each wide clause. Strict '
                  'multiplicity over independent local words or free Boolean tags. Python replay is finite.',
                  census=census(), registered_consumers=roster, prefixes=checks, replay=comparison,
                  tests_run=result.testsRun, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
