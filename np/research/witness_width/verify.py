"""Rebuild the width theorems, audit axioms and compare both witness directions."""

from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path

from np.classic import VertexSubset
from np.families.numeric import SubsetSum
from np.graphs import Graph
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.registry import build_reduction, registry
from np.research.lean_checked_replay import checked_build
from np.testing.fixtures import cases
from . import plans

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LOCAL = ('pseudo_boolean', 'maxsat', 'set_cover_ilp', 'graph_deletion', 'set_matching',
         'circuits', 'mixed_radix', 'long_walks', 'hamiltonian_ports', 'triples')
INPUTS = (
    'research/witness_width/plans.py', 'research/witness_width/verify.py',
    'research/lean_route_build.py', 'research/graph_deletion/lean_replay.py',
    'research/graph_deletion/verify_fan.py', 'testing/fixtures.py', 'optimality/memory.py',
    'registry.py', 'lab.py', 'reductions.py', 'reductions.json', 'reduction_formulas.json',
    'formulas.py', 'model.py', 'classic.py', 'classic_sizes.py', 'graphs.py',
    'set_cover.py', 'set_sizes.py', 'circuits.py',
    *(p.relative_to(ROOT).as_posix() for folder in ('transforms', 'families', 'encodings')
      for p in sorted((ROOT / folder).glob('*.py'))),
    *(p.relative_to(ROOT).as_posix() for p in sorted((ROOT / 'fixtures').glob('*.json'))),
)
COMMON = tuple('NPFormal.WitnessWidth.' + name for name in (
    'Space.capacity', 'Space.full_iff', 'floor', 'Plan.counts', 'Plan.inherit_full',
    'Plan.optimal', 'Plan.arbitrary_divisor', 'star', 'star_optimal', 'dense', 'tie', 'shape',
    'rigid', 'strict_ilp', 'padded_valid', 'padded_sum', 'graph_columns', 'cover_columns',
    'input_bound',
))
SEEDS = {
    **{kind: f'graphs .{k}' for kind, k in plans.KINDS.items()},
    'set-packing': 'fun n => (graphs .independent n).send independentPacking',
    'set-cover': 'fun n => (graphs .cover n).send graphCover',
    'hitting-set': 'fun n => (graphs .cover n).send graphHitting',
    '3sat': 'emptyThree', 'sat': 'fun n => (emptyThree n).send includeThree',
    plans.ILP: 'emptyILP', plans.PB: 'fun n => (emptyILP n).send ilpPB',
    'subset-sum': 'emptySum', 'knapsack': 'fun n => (emptySum n).send sumBag',
}


def seeds(n):
    graph = Graph(n, (), False)
    independent = VertexSubset(graph, 0, 'independent-set')
    cover = VertexSubset(graph, n, 'vertex-cover')
    clique = VertexSubset(Graph(n, tuple(combinations(range(n), 2)), False), 0, 'clique')
    system = build_reduction('SC03-set-cover', cover).target
    ilp = build_reduction('SC02-set-cover', system).target
    zeros = SubsetSum((0,) * n, 0, 1, 1)
    return {
        'independent-set': independent, 'clique': clique, 'vertex-cover': cover,
        'set-cover': system, 'hitting-set': build_reduction('SC03-hitting-set', cover).target,
        'set-packing': build_reduction('SM02', independent).target,
        'sat': CNF(n, ()), '3sat': CNF(n, ()), plans.ILP: ilp,
        plans.PB: build_reduction('C03', ilp).target,
        'subset-sum': zeros, 'knapsack': build_reduction('K25-sum-knapsack', zeros).target,
    }


def width(p):
    return p.parameters['witness_bits']


def models(p):
    return {w for w in product((False, True), repeat=width(p)) if p.accepts(w)}


def inventory(row, p, expected, stats, replay=None):
    r = plans.build(row, p)
    n, m, q = width(p), width(r.target), count_factor(r)
    assert m <= n + row['extra_bits'] and q == 1 << row['extra_bits']
    source, target = models(p), models(r.target)
    assert len(source) == recover_count(r, len(target)) == expected
    assert (len(target) > expected) == bool(expected and q > 1)
    images, trace = set(), []
    for x, digit in product(source, range(q)):
        y = encode_with_tag(r, x, digit)
        assert y not in images
        images.add(y)
        back, tag = decode_with_tag(r, y)
        assert (back, tag) == (x, digit)
        if replay is not None:
            trace.append([*x, digit, *y, *back, tag])
    assert images == target
    if 2 * expected > 2**n:
        assert m == n + row['extra_bits']
        stats['dense'] += 1
    if replay is not None:
        assert expected == 2**n
        assert replay[0] == [n, m, q] and sorted(replay[1:]) == sorted(trace), (row, n)
        stats['lean_round_trips'] += len(trace)
        stats['lean_instances'] += 1
    stats['instances'] += 1
    stats['target_models'] += len(images)
    stats['negative' if not source else 'strict_positive' if q > 1 else 'exact_positive'] += 1
    return r.target


def check_graphs():
    """All labelled graphs of orders 0..4, including every threshold transition."""
    stats = Counter()
    for n in range(5):
        pairs = tuple(combinations(range(n), 2))
        canonical = seeds(n)
        for mask in range(1 << len(pairs)):
            edges = tuple(e for i, e in enumerate(pairs) if mask >> i & 1)
            g = Graph(n, edges, False)
            star = any(all(v in e for e in edges) for v in range(n))
            for k in range(-1, n + 2):
                for kind in plans.KINDS:
                    p = VertexSubset(g, k, kind)
                    count = len(models(p))
                    stats['graphs_with_threshold'] += 1
                    if star and k <= 0 and kind == 'independent-set':
                        assert 2 * count > 2**n
                        stats['stars'] += 1
                    if count == 2**n:
                        ref = canonical[kind]
                        assert g == ref.graph and ref.parameters['b_k'] <= p.parameters['b_k']
                        stats['ties'] += 1
    return dict(stats)


def calls(rows):
    return [f'  probe "route_{i}" route_{i} ({SEEDS[r["source"]]})' for i, r in enumerate(rows)]


def compare(rows, results):
    samples = [seeds(n) for n in range(5)]
    fixtures = [c for c in cases().values() if c.problem in SEEDS and width(c.instance) <= 6]
    stats = Counter()
    for i, (row, (name, records)) in enumerate(zip(rows, results, strict=True)):
        assert name == f'route_{i}'
        src = row['source']
        for n, (sample, record) in enumerate(zip(samples, records, strict=True)):
            actual = inventory(row, sample[src], 2**n, stats, record)
            if src in plans.KINDS and row['target'] in plans.KINDS:
                assert actual == sample[row['target']]
        tests = [c for c in fixtures if c.problem == src]
        assert {bool(c.expected_count) for c in tests} == {False, True}
        for c in tests:
            inventory(row, c.instance, c.expected_count, stats)
    return dict(stats)


def check_cube(rows):
    """Every subset of the eight distinct signed ternary clauses."""
    stats = Counter()
    cube = tuple(product((1, -1), (2, -2), (3, -3)))
    maps = [row for row in rows if row['source'] == '3sat']
    for mask in range(256):
        clauses = tuple(c for i, c in enumerate(cube) if mask >> i & 1)
        p = CNF(3, clauses)
        for row in maps:
            inventory(row, p, 8 - len(clauses), stats)
    assert stats['negative'] == len(maps)
    return dict(stats)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required for exhaustive verification')
    memory = limit_memory(1450)
    rows = plans.roster(registry())
    declarations = [*COMMON, *(r['declaration'] for r in rows)]
    with checked_build(ROOT, modules=('WidthProbes',), inputs=INPUTS, receipts=(),
                       local_roots=(HERE, *(ROOT/'research'/d for d in LOCAL)),
                       namespace=plans.MODULE, generated=plans.generate(rows),
                       declarations=declarations) as (replay, metadata):
        prelude = f'import {plans.MODULE}\nopen NPFormal.WitnessWidth NPFormal.{plans.MODULE}'
        stats = compare(rows, replay(prelude, calls(rows), 20))
        graphs = check_graphs()
        cube = check_cube(rows)
    report = dict(successful=True, scope='Worst-case ordinary target witness bits per source witness width. '
                  'Exact counts or strict division by an integer at least two. '
                  'Python correspondence is finite. No wire-size or decision-only lower bound.',
                  plans=rows, generated_sha256=plans.digest(rows), replay=stats, graph_checks=graphs,
                  signed_cube=cube,
                  memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/plans.RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(stats, graphs, cube, flush=True)


if __name__ == '__main__':
    main()
