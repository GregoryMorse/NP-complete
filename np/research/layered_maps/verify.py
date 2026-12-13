"""Audit the Lean proofs, graph and witness correspondence, and ranked suffixes."""

from collections import Counter
from itertools import product
import json
from pathlib import Path
import unittest

from np.families.graph_maps import models, count
from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.registry import registry
from np.routing import build_path, route_registry
from np.testing.fixtures import boundary_examples
from np.transforms.graph_maps import csp_to_typed_map
from np.research.lean_checked_replay import checked_build
from np.research.layered_maps import routes
from np.tests.test_layered_maps import LayeredTests, examples, sources, census

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULE = 'AuditedLayeredMaps'
RECEIPT = 'results/layered-maps-lean.json'
INPUTS = (
    'research/layered_maps/routes.py', 'research/layered_maps/verify.py',
    'tests/test_layered_maps.py', 'research/bijective_context.py',
    'research/lean_route_build.py', 'research/graph_deletion/lean_replay.py',
    'research/graph_deletion/verify_fan.py',
    'optimality/memory.py', 'reductions.py', 'routing.py', 'registry.py', 'model.py', 'graphs.py',
    'classic.py', 'classic_sizes.py', 'formulas.py', 'testing/fixtures.py', 'lab.py',
    'routes.json', 'reductions.json', 'reduction_formulas.json',
    *(p.relative_to(ROOT).as_posix() for p in sorted((ROOT/'fixtures').glob('*.json'))),
    *(p.relative_to(ROOT).as_posix() for folder in ('transforms', 'encodings', 'families')
      for p in sorted((ROOT/folder).glob('*.py'))),
)
DECLARATIONS = tuple('Layered.' + name for name in (
    'path_iff forward rigidity required least ids linked_iff graph restore unpack choices plain bit '
    'trivialPair labels finite binary twice binaryTwice counts arcs_le include_inj monotone '
    'exactMinimum strictFrontier exactEmitted strictEmitted patternCode patternSize asRaw hostCode '
    'hostSize sizes closed badVector nullVector isolatedVector needsCopy floorFalse floorTwo'
).split())


def call(p):
    rows = ','.join(f'({list(scope)},{list(map(list, table))})' for scope, table in p.tables)
    return f'  Layered.probe ({list(map(list, p.domains))},[{rows}])'


def image(q):
    return [q.pattern.directed, [q.pattern.nvertices, [q.pattern.edges, [q.host.nvertices, q.host.edges]]]]


def compare(replay):
    inputs = list(examples())
    stats = Counter()
    samples = replay(f'import {MODULE}', [call(p) for p in inputs], 8)
    for p, (graph, words, branches) in zip(inputs, samples, strict=True):
        xs = sources(p)
        r = routes.build(p)
        expected = [[w, [r.encode(w), r.decode(r.encode(w))]] for w in xs]
        assert graph == json.loads(json.dumps(image(r.target)))
        assert sorted(words) == sorted(json.loads(json.dumps(expected)))
        stats['profiles'] += 1
        stats['negative'] += not xs
        stats['exact_words'] += len(xs)
        layers = range(len(routes.plan(p).sizes)) or (None,)
        for k, (view, pairs) in zip(layers, branches, strict=True):
            c = routes.build(p, contract='strict_division', layer=k)
            expected = []
            for w, tag in product(xs, range(2)):
                y = encode_with_tag(c, w, tag)
                expected.append([y, decode_with_tag(c, y)])
            assert view == json.loads(json.dumps(image(c.target)))
            assert sorted(pairs) == sorted(json.loads(json.dumps(expected)))
            stats['doubled_layouts'] += 1
            stats['doubled_words'] += len(expected)
    return dict(stats)


def check_prefixes(roster):
    stats = Counter()
    for ok in (False, True):
        inputs = boundary_examples(ok)
        for row in roster:
            src = inputs[row['source']]
            original = tuple(oracle_models(src))
            assert len(original) == int(ok)
            prefix = build_path(row['source'], row['prefix'], src)
            old = csp_to_typed_map(prefix.target, source_id=prefix.target_id).target
            for mode in routes.CONTRACTS:
                r = routes.through_prefix(prefix, row['target'], contract=mode)
                assert (r.source_id, r.target_id) == (row['source'], row['target'])
                assert r.predicted_size == r.target.size
                actual = set(models(r.target))
                assert count(r.target) == len(actual)
                d = count_factor(r)
                assert d == 1+int(mode == 'strict_division')
                assert recover_count(r, len(actual)) == len(original)
                pairs = set(product(original, range(d)))
                assert {encode_with_tag(r, w, tag) for w, tag in pairs} == actual
                assert {decode_with_tag(r, y) for y in actual} == pairs
                assert bool(actual) == ok
                stats['complete_inventories'] += 1
                stats[mode+'_'+('positive' if ok else 'negative')] += 1
                stats['target_words'] += len(actual)
                if mode == 'exact':
                    a, b = routes.vector(r.target), routes.vector(old)
                    assert a[0] <= b[0] and a[1] <= b[1] and a[2] <= b[2]
                    stats['smaller_host_order'] += a[2] < b[2]
                    stats['larger_host_arc_count'] += a[3] > b[3]
                    stats['smaller_host_arc_count'] += a[3] < b[3]
                    stats['host_vertices_saved'] += b[2]-a[2]
    return dict(stats)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required for complete layer checks')
    memory = limit_memory(1450)
    roster = list(routes.consumers(registry(), route_registry()))
    assert roster and len(roster) == len({row['id'] for row in roster})
    with checked_build(ROOT, modules=('LayerProbe',), inputs=INPUTS, receipts=(),
                       local_roots=(HERE,), namespace=MODULE, generated='import LayerProbe\n',
                       declarations=DECLARATIONS) as (replay, metadata):
        comparison = compare(replay)
        print(comparison, flush=True)
        profiles = check_prefixes(roster)
        print(profiles, flush=True)
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(LayeredTests)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not result.wasSuccessful() or result.testsRun != 4:
            raise RuntimeError('incomplete graph checks')
    report = dict(successful=True, scope='Fixed bijective prefix, block order and local candidates. '
                  'Strictly increasing ranks alone identify the layers. Retain every incidence and '
                  'all locally compatible pairs on selected links. Copies are uniform within each '
                  'layer. The strict frontier requires at least one doubled or larger layer. '
                  'Python correspondence is finite.',
                  registered_consumers=roster, prefixes=profiles, replay=comparison,
                  census=census(), tests_run=result.testsRun, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
