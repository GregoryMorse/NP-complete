"""Lean kernel audit, cross-language coloring data and all ranked applications."""

from collections import Counter
import json
from pathlib import Path
import unittest

from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import encode_with_tag, decode_with_tag
from np.registry import registry
from np.routing import build_path, route_registry
from np.testing.fixtures import boundary_examples
from np.transforms.graph_maps import sat_to_precoloring
from np.research.lean_checked_replay import checked_build
from np.research.color_path import routes
from np.tests.test_color_path import ColorPathTests, examples, sources, census, inventory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULE = 'AuditedColorPath'
RECEIPT = 'results/color-path-lean.json'
INPUTS = (
    'research/color_path/routes.py', 'research/color_path/verify.py',
    'tests/test_color_path.py', 'research/bijective_context.py',
    'research/lean_route_build.py', 'research/graph_deletion/lean_replay.py',
    'research/graph_deletion/verify_fan.py',
    'counting_contracts.py', 'optimality/memory.py', 'reductions.py', 'routing.py', 'registry.py', 'model.py', 'graphs.py',
    'classic.py', 'classic_sizes.py', 'formulas.py', 'testing/fixtures.py', 'lab.py',
    'routes.json', 'reductions.json', 'reduction_formulas.json',
    *(p.relative_to(ROOT).as_posix() for p in sorted((ROOT/'fixtures').glob('*.json'))),
    *(p.relative_to(ROOT).as_posix() for folder in ('transforms', 'encodings', 'families')
      for p in sorted((ROOT/folder).glob('*.py'))),
)
DECLARATIONS = tuple('ColorPath.' + name for name in (
    'transition Cell.localBound Cell.bound Cell.cap Cell.minimum Cell.incident Cell.needsHelper '
    'Cell.unique Cell.attained localLaw path_spec checkLast finish_spec emit_spec labels attained '
    'phaseMinimum involution converted hitRow semantics liveCodec frameCodec raw normalized addFree '
    'noColor pre strict three threeStrict lists listsStrict threeLists threeListsStrict counts '
    'path_size emit_size gate_count plan_size plan_use retained orders splitNeedsTwo private_cost '
    'split_of_two minimum reaches triangle_minimum'
).split()) + ('NPFormal.PalettePermutations.factorSix', 'NPFormal.PalettePermutations.normalizedCodec',
             'NPFormal.PaletteTrim.witnesses', 'NPFormal.ColorTableBridge.preToLists')


def call(i, p):
    def row(xs):
        return '[' + ','.join(f'⟨{abs(x)-1},{str(x>0).lower()}⟩' for x in xs) + ']'
    return f'  ColorPath.probe "path-{i}" ⟨{p.nvars},[{",".join(map(row, p.clauses))}]⟩'


def view(q):
    graph = [q.graph.nvertices, q.graph.edges]
    return graph if q.parameters['kind'] in routes.RAW else [graph, q.fixed]


def fibers(r, x, d):
    result = []
    for tag in range(d):
        y = encode_with_tag(r, x, tag)
        result.append([y, *decode_with_tag(r, y)])
    return result


def compare(replay):
    inputs = list(examples())
    stats = Counter()
    samples = replay(f'import {MODULE}', [call(i, p) for i, p in enumerate(inputs)], 8)
    for p, sample in zip(inputs, samples, strict=True):
        e = routes.build(p)
        t = routes.build(p, contract='strict_division')
        n = routes.build(p, routes.NORMALIZED[0])
        r = routes.build(p, routes.RAW[0], contract='strict_division')
        assert n.target.graph == r.target.graph
        words = []
        for x in sources(p):
            y, z = e.encode(x), n.encode(x)
            words.append([x, y, e.decode(y), fibers(t, x, 3), z, n.decode(z), fibers(r, x, 6)])
        expected = [view(q.target) for q in (e, t, r)] + [words]
        sample[-1].sort()
        assert sample == json.loads(json.dumps(expected)), (p, sample[:3], expected[:3])
        stats['profiles'] += 1
        stats['negative'] += not words
        stats['assignments'] += len(words)
        stats['target_words'] += len(words)*11
        old = sat_to_precoloring(p).target.graph
        stats['old_vertices'] += old.nvertices
        stats['new_vertices'] += e.target.graph.nvertices
        stats['old_edges'] += len(old.edges)
        stats['new_edges'] += len(e.target.graph.edges)
    return dict(stats)


def check_prefixes(roster, raw):
    stats = Counter()
    for ok in (False, True):
        inputs = boundary_examples(ok)
        for row in roster:
            src = inputs[row['source']]
            original = tuple(oracle_models(src))
            assert len(original) == int(ok)
            prefix = build_path(row['source'], row['prefix'], src)
            for mode in routes.CONTRACTS:
                t = row['target']
                if raw and mode == 'exact':
                    t = 'normalized-'+t
                r = routes.through_prefix(prefix, t, contract=mode)
                assert (r.source_id, r.target_id) == (row['source'], t)
                factor = 6 if t in routes.RAW else 3 if mode == 'strict_division' else 1
                found = inventory(r, original, factor)
                assert bool(found) == ok
                stats['complete_inventories'] += 1
                stats[mode+'_'+('positive' if ok else 'negative')] += 1
                stats['target_words'] += len(found)
                if t in routes.NORMALIZED:
                    stats['normalized_inventories'] += 1
    return dict(stats)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required for complete palette checks')
    memory = limit_memory(1450)
    data, catalogue = registry(), route_registry()
    roster = list(routes.consumers(data, catalogue))
    raw = list(routes.raw_consumers(data, catalogue))
    assert roster and raw and len(roster+raw) == len({row['id'] for row in roster+raw})
    with checked_build(ROOT, modules=('ShiftProbes',), inputs=INPUTS, receipts=(),
                       local_roots=(HERE, ROOT/'research/color_tables'), namespace=MODULE,
                       generated='import ShiftProbes\n', declarations=DECLARATIONS) as (replay, metadata):
        comparison = compare(replay)
        print(comparison, flush=True)
        profiles = check_prefixes(roster, False)
        labelled = check_prefixes(raw, True)
        print(profiles, labelled, flush=True)
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(ColorPathTests)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not result.wasSuccessful() or result.testsRun != 5:
            raise RuntimeError('incomplete color path tests')
    report = dict(successful=True, scope='Fix the incoming bijection, clause order and first terminal, '
                  'pin policy, shared signed input bank and independent two-palette OR updates. '
                  'Minimize vertices and edge requests before deduplication. Precolor and list '
                  'outputs use factor three for strict division. Raw palette outputs use factor six. '
                  'Only the normalized companion of the latter is exact. Python correspondence is finite.',
                  registered_consumers=roster, raw_consumers=raw, prefixes=profiles, labelled=labelled,
                  replay=comparison, census=census(), tests_run=result.testsRun, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
