"""Audit typed final maps and minima for six atlas comparison classes."""
from collections import Counter
import csv
from itertools import combinations, permutations, product
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from np.atlas.constructions import make_step
from np.families.boolean import TripleFormula
from np.families.color_lists import ListColoring3, Precoloring3, color_lists
from np.families.coloring import Coloring
from np.families.numeric import Knapsack, Partition, SubsetSum
from np.families.paths import STPath
from np.families.set_matching import PerfectThreeMatching
from np.graphs import Graph
from np.rubin import HamiltonianPath
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction, registry
from np.research.atlas import verify as atlas
from np.research.atlas.terminal import optimize
from np.research.lean_checked_replay import checked_build
from np.testing.fixtures import boundary_examples

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RECEIPT = 'results/atlas-interfaces-lean.json'


CLASSES = ('capacity', 'conflicts', 'colors', 'costs', 'amounts', 'triples')


def entries():
    with (HERE.parent/'comparisons.csv').open(encoding='utf-8', newline='') as source:
        return [r for r in csv.DictReader(source) if r['class'] in CLASSES]


# The wire format agrees with AtlasInterfaces.parse. Modes 17 to 19
# exercise the final numeric maps independently of their three prefixes.
TARGETS = ('x3c', '3-dimensional-matching', 'independent-set', 'clique', 'vertex-cover',
           'list-3-coloring', 'precoloring-extension-3', 'graph-coloring',
           'undirected-hamiltonian-cycle', 'directed-hamiltonian-cycle',
           'undirected-hamiltonian-path', 'st-directed-hamiltonian-path',
           '1-in-3sat', 'nae-3sat', 'subset-sum', 'knapsack', 'partition',
           'partition', 'subset-sum', 'knapsack')


def roster():
    rows = {TARGETS.index(r['source'] if r['target'] == 'tsp' else r['target']): r
            for r in entries()}
    assert set(rows) == set(range(17)) and len(entries()) == 17
    return rows


def profiles():
    rows = roster()
    samples = [boundary_examples(False), boundary_examples(True),
               atlas.worked((r['source'], r['target']) for r in rows.values())]
    return {mode: [sample[r['source']] for sample in samples] for mode, r in rows.items()}


def graphs(n, directed=False):
    pairs = list((permutations if directed else combinations)(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield Graph(n, tuple(e for i, e in enumerate(pairs) if mask >> i & 1), directed)


def examples():
    # Include every subset of the eight possible labelled 2-by-2-by-2 choices.
    for n in range(3):
        cells = list(product(range(n), repeat=3))
        for mask in range(1 << len(cells)):
            p = PerfectThreeMatching(n, tuple(t for j, t in enumerate(cells) if mask >> j & 1))
            for mode in range(5):
                yield mode, p
    for n in range(4):
        for g in graphs(n):
            for codes in product(range(4), repeat=n):
                yield 5, Precoloring3(g, tuple((i, c) for i, c in enumerate(codes) if c < 3))
            for masks in product(range(8), repeat=n):
                yield 6, ListColoring3(g, tuple(tuple(c for c in range(3) if x >> c & 1) for x in masks))
    for n in range(5):
        for g in graphs(n):
            yield 7, Coloring(g, 3, kind='3-coloring')
            yield 8, g
            yield 10, HamiltonianPath(g)
        if n <= 3:
            for g in graphs(n, True):
                yield 9, g
                for a, b in product(range(n), repeat=2):
                    yield 11, STPath(g, a, b)
    for mode, n in ((12, 3), (13, 4)):
        rows = list(product(range(1, n+1), repeat=3) if mode == 12 else permutations(range(1, n+1), 3))
        for size in range(3):
            for tape in product(rows, repeat=size):
                yield mode, TripleFormula(n, tape, 'positive-'+TARGETS[mode])
    for n in range(4):
        for xs in product(range(1, 5), repeat=n):
            for mode in (14, 15, 17):
                yield mode, Partition(xs, 6)
        for xs in product(range(4), repeat=n):
            for b in range(sum(xs)+2):
                for mode in (16, 18):
                    yield mode, SubsetSum(xs, b, 5, 6)
    for n in range(3):
        for xs in product((0, 2, 4), repeat=n):
            for ys in product((0, 3, 6), repeat=n):
                for a, b in product((0, 1, 4), (0, 2, 6)):
                    yield 19, Knapsack(xs, ys, a, b, 5, 5, 5, 5)
    big = 1 << 129
    yield 17, Partition((big, 3*big, 2*big), 160)
    yield 18, SubsetSum((big, 0, 3*big), big, 160, 160)
    yield 19, Knapsack((big, big), (9, 3), big, 6, 160, 6, 160, 6)


def fixtures():
    plans, programs = {}, {}
    rows = roster()
    for mode, samples in profiles().items():
        plans[rows[mode]['atlas_id']] = [programs.setdefault((mode, p), len(programs)) for p in samples]
    for key in examples():
        programs.setdefault(key, len(programs))
    return plans, list(programs)


def masks(g):
    return [sum(1 << j for j in row) for row in g.adjacency]


def packet(m, p):
    if m < 5:
        return [[m, p.part_size], *p.triples]
    if m < 8:
        codes = ([dict(p.fixed).get(i, 3) for i in range(p.graph.nvertices)] if m == 5 else
                 [sum(1 << c for c in row) for row in p.lists] if m == 6 else [])
        return [[m], masks(p.graph), codes]
    if m < 12:
        return [[m, p.start, p.end] if m == 11 else [m, 0, 0], masks(p if m < 10 else p.graph)]
    if m < 14:
        return [[m, p.nvars], *([x-1 for x in t] for t in p.clauses)]
    if m in (14, 15, 17):
        return [[m], p.items]
    if m in (16, 18):
        return [[m, p.target], p.items]
    return [[m, p.capacity, p.goal], p.weights, p.profits]


def fields(m, q):
    if m == 0:
        return [q.universe, q.sets]
    if m == 1:
        return [q.part_sizes, q.threshold, q.triples]
    if m < 5:
        return [q.graph.nvertices, q.threshold, q.graph.edges]
    if m in (5, 6):
        return [q.graph.nvertices, q.graph.edges, q.lists if m == 5 else q.fixed]
    if m == 7:
        return [q.graph.nvertices, q.colors, q.graph.edges]
    if m < 12:
        return [q.nvertices, q.bit_width, q.budget, q.budget_bits, q.parameters['integer_payload_bits'], q.weights]
    if m < 14:
        return [q.nvars, q.clauses]
    if m in (16, 17):
        return [q.items, q.item_bits]
    if m in (14, 18):
        return [q.items, q.target, q.item_bits, q.target_bits]
    return [q.weights, q.profits, q.capacity, q.goal, q.weight_bits, q.profit_bits, q.capacity_bits, q.goal_bits]


def execute(m, p, rows):
    stages = []
    if m >= 17:
        return stages, optimize(p, TARGETS[m])
    for key in rows[m]['steps'].split():
        r = make_step(key, p)
        assert r.counting == 'bijective' and r.predicted_size == r.target.size
        if key.startswith('AT-min-'):
            raw = build_reduction(key.removeprefix('AT-min-'), p).target
            assert optimize(raw, TARGETS[m]) == r.target
        stages.append(r)
        p = r.target
    return stages, p


def tours(q):
    # Every feasible zero-budget tour stays on zero-weight contacts.
    # Traverse all such paths independently of the source encoder.
    assert q.budget == 0
    n = q.nvertices
    if n < 3:
        return

    def visit(path):
        if len(path) == n:
            if path[1] < path[-1] and not q.weights[path[-1]][0]:
                yield path
            return
        for v in range(1, n):
            if v not in path and not q.weights[path[-1]][v]:
                yield from visit(path+(v,))

    yield from visit((0,))


def models(m, p, source, report):
    if 5 <= m < 8:
        # Enumerate all permitted domain words, before any edge tests.
        candidates = product(*color_lists(p))
    elif 8 <= m < 12:
        if source:
            candidates = permutations(range(p.nvertices if m < 10 else p.graph.nvertices))
        elif p.nvertices <= 7:
            candidates = permutations(range(p.nvertices))
        else:
            candidates = tours(p)
    else:
        candidates = product((False, True), repeat=p.parameters['witness_bits'])
    key = 'source_candidates' if source else 'target_candidates'
    accepted = set()
    for word in candidates:
        report[key] += 1
        if p.accepts(word):
            accepted.add(word)
    return accepted


def check(mode, p, observed, rows, report):
    stages, q = execute(mode, p, rows)
    # The color graph's edge list is unordered in the Lean interface.
    # Compare multiplicities as well as coordinates.
    if mode in (5, 6):
        observed[1].sort()
    assert observed == json.loads(json.dumps(fields(mode, q))), (mode, p, observed, q)
    left = models(mode, p, True, report)
    right = models(mode, q, False, report)
    assert len(left) == len(right), (mode, p, q)
    image = set()
    for word in left:
        current = word
        for step in stages:
            dest = step.encode(current)
            assert step.target.accepts(dest) and step.decode(dest) == current
            current = dest
        image.add(current)
    assert image == right, (mode, p, q)
    for word in right:
        current = word
        for step in reversed(stages):
            original = step.decode(current)
            assert step.source.accepts(original) and step.encode(original) == current
            current = original
        assert current in left
    report['programs'] += 1
    report['models'] += len(left)
    report['unsatisfiable'] += int(not left)
    report['multiple'] += int(len(left) > 1)
    if mode >= 17:
        report['scale_only'] += 1
        assert optimize(q, TARGETS[mode]) == q
    else:
        report[rows[mode]['class']] += 1


def names(module, *items):
    return [f'NPFormal.{module}.{name}' for name in items]


FAMILY = {
    'capacity': names('AtlasMatch', 'room_iff', 'reservation', 'capacity', 'selected_room', 'capacity_counts')
                + names('MatchingPorts', 'toX3C', 'toThreshold', 'tight_threshold', 'x3c_dimensions',
                        'threshold_dimensions'),
    'conflicts': names('AtlasMatch', 'route', 'dimensions', 'edge', 'attains', 'minimum', 'counts')
                 + names('MatchingTransfers', 'packing_overlap', 'perfectToPacking')
                 + names('SetPackingBridge', 'toIndependent') + names('SubsetDuality', 'reduction'),
    'colors': names('AtlasColors', 'tables', 'minimum', 'valid', 'fixed_valid', 'gm02', 'gm03',
                    'gm02_minimum', 'gm03_minimum', 'raw_minimum') + names('RawColorWords', 'includeThree'),
    'costs': names('AtlasPrices', 'cycle', 'directed', 'pinned', 'path', 'parameters', 'minimum',
                   'equality', 'counts') + names('HamiltonianCosts', 'unsigned_format_optimum', 'reduction'),
    'triples': names('AtlasTriples', 'twice', 'swap', 'symmetric', 'laws', 'permuted', 'semantics',
                     'ordering', 'represents', 'records', 'attains', 'minimum', 'all_rows', 'valid', 'route'),
    'amounts': names('AtlasScale', 'positive', 'common', 'recover', 'hom', 'primitive', 'attains',
                     'multiples', 'fit', 'minimum', 'weight_eq', 'bound_eq')
               + names('AtlasAmounts', 'sum_valid', 'partition_valid', 'knapsack_valid', 'toSum',
                       'toPartition', 'toKnapsack', 'widths', 'sum_minimum', 'partition_minimum',
                       'knapsack_minimum'),
}
DECLARATIONS = [
    *names('AtlasPairs', 'distinct', 'member', 'least', 'counts'),
    *(name for group in FAMILY.values() for name in group),
    *names('AtlasInterfaces', 'matching', 'color', 'prices', 'triples', 'fromPart', 'sack', 'parse'),
]
ROOTS = ('set_matching', 'color_tables', 'triples', 'atlas/basis', 'hamiltonian_cycle_paths',
         'hamiltonian_cycle_destinations', 'native_hamiltonian_paths', 'fixed_path_cycle',
         'hamiltonian_guarded_ports')


def replay(programs, observations):
    rows, report = roster(), Counter()
    # Read the registered constructors once for this immutable replay.
    with patch('np.registry.registry', return_value=registry()):
        for (m, p), seen in zip(programs, observations, strict=True):
            check(m, p, seen, rows, report)
    return report


def main():
    memory = limit_memory(1450)
    plans, programs = fixtures()
    namespace = 'AuditedAtlasInterfaces'
    with checked_build(
        ROOT, modules=('AtlasInterfaces',), inputs=[*atlas.inputs(), 'research/atlas/interfaces/verify.py'],
        receipts=(), local_roots=(HERE, *(ROOT/'research'/folder for folder in ROOTS)),
        namespace=namespace, generated='import AtlasInterfaces\n', declarations=DECLARATIONS,
    ) as (run, metadata), TemporaryDirectory(dir=ROOT/'tmp', prefix='atlas-interfaces-') as tmp:
        path = Path(tmp)/'interfaces.json'
        path.write_text(json.dumps([packet(*p) for p in programs]), encoding='utf-8')
        calls = [f'  NPFormal.AtlasInterfaces.replay "{path.resolve().as_posix()}"']
        report = replay(programs, run('import '+namespace, calls, 1))
    result = dict(successful=True, plans=plans, replay=report, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(report, len(plans), result['peak_job_commit_bytes'], flush=True)


if __name__ == '__main__':
    main()
