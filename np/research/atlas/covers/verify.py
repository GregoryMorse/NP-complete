"""Audit permutation-cover support, graph layouts and canonical spanning witnesses."""
from collections import Counter
import csv
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from np.atlas.constructions import make_step
from np.families.paths import STPath
from np.families.walks import LongestWalk
from np.graphs import Graph
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction
from np.research.atlas import verify as atlas
from np.research.atlas.terminal import optimize
from np.research.lean_checked_replay import checked_build
from np.rubin import HamiltonianPath
from np.testing.fixtures import boundary_examples

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RECEIPT = 'results/atlas-covers-lean.json'


def entries():
    with (HERE.parent/'comparisons.csv').open(encoding='utf-8', newline='') as source:
        return [r for r in csv.DictReader(source) if r['class'] == 'covers']


def terminal_inputs():
    rows = entries()
    sources = [boundary_examples(False), boundary_examples(True),
               atlas.worked((r['source'], r['target']) for r in rows)]
    for row in rows:
        path = row['steps'].split()
        for sample in sources:
            p = sample[row['source']]
            for step in path[:-1]:
                p = make_step(step, p).target
            q = build_reduction(path[-1].removeprefix('AT-min-'), p).target
            assert optimize(q, row['target']) == make_step(path[-1], p).target
            yield row, q


def graphs(n, directed):
    pairs = list((permutations if directed else combinations)(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield Graph(n, tuple(e for i, e in enumerate(pairs) if mask & (1 << i)), directed)


def examples():
    # Include every labelled digraph through order four and undirected graph
    # through order five. Endpoints may coincide, even on a singleton graph.
    for directed, limit in ((True, 4), (False, 5)):
        for n in range(limit+1):
            for g in graphs(n, directed):
                prefix = 'directed-' if directed else 'undirected-'
                yield prefix+'hamiltonian-cycle', g
                yield prefix+'hamiltonian-path', HamiltonianPath(g)
                if directed and n <= 3:
                    for s, t in product(range(n), repeat=2):
                        yield 'st-directed-hamiltonian-path', STPath(g, s, t)
                if not directed:
                    for kind in ('longest-cycle', 'longest-path'):
                        for k in (n, n+1):
                            yield kind, LongestWalk(g, k, kind)


def graph(q):
    return q if isinstance(q, Graph) else q.graph


def packet(kind, q):
    g = graph(q)
    s, t = (q.start, q.end) if isinstance(q, STPath) else (0, 0)
    mode = 2 if isinstance(q, STPath) else int(kind.endswith('path'))
    return (int(g.directed), mode, s, t, *(sum(1 << j for j in row) for row in g.adjacency))


def matching_oracle(case):
    """Count perfect matchings by subsets of used columns. Lean puts the dummy first."""
    _, mode, s, t, *rows = case
    if mode:
        rows = [sum(2 << i for i in range(len(rows)) if mode == 1 or i == s),
                *((row << 1) | int(mode == 1 or i == t) for i, row in enumerate(rows))]
    supported = set()

    @lru_cache(None)
    def count(used):
        i = used.bit_count()
        if i == len(rows):
            return 1
        total, options = 0, rows[i] & ~used
        while options:
            bit = options & -options
            options -= bit
            ways = count(used | bit)
            if ways:
                supported.add((i, bit.bit_length()-1))
            total += ways
        return total

    value = count(0)
    count.cache_clear()
    return value, sorted(supported)


def check_table(case, observed, report):
    total, arcs = matching_oracle(case)
    assert observed['exists'] == bool(total)
    assert observed['arcs'] == list(map(list, arcs))
    directed, mode = case[:2]
    shift = int(mode != 0)
    raw = [(i-shift, j-shift) for i, j in arcs if i >= shift and j >= shift]
    projected = raw if directed else sorted({tuple(sorted(e)) for e in raw})
    assert observed['edges'] == list(map(list, projected))
    report['tables'] += 1
    report['matchings'] += total
    report['infeasible'] += int(total == 0)
    report['supported_arcs'] += len(arcs)
    report['projected_edges'] += len(projected)


def witnesses(kind, q):
    # For larger sparse fixtures enumerate simple full traversals by adjacency
    # instead of iterating n! words. For tiny longest-walk cases check short
    # words too, including the empty word at the zero-vertex boundary.
    g = graph(q)
    n = g.nvertices
    if n <= 5:
        lengths = range(n+1) if isinstance(q, LongestWalk) else [n]
        for k in lengths:
            yield from permutations(range(n), k)
        return
    adj = g.adjacency
    starts = [q.start] if isinstance(q, STPath) else [0] if kind.endswith('cycle') else range(n)
    stack = [(i,) for i in starts]
    while stack:
        word = stack.pop()
        if len(word) == n:
            yield word
        else:
            stack.extend(word+(j,) for j in adj[word[-1]] if j not in word)


def check_program(kind, q, observed, report):
    out = optimize(q, kind)
    g, h = graph(q), graph(out)
    assert list(map(list, h.edges)) == observed['edges']
    assert (h.nvertices, h.directed) == (g.nvertices, g.directed)
    assert optimize(out, kind) == out
    # Out is a subgraph. Every possible accepted output word is therefore
    # in the candidate list obtained from the input graph.
    models = 0
    for word in witnesses(kind, q):
        good = q.accepts(word)
        assert good == out.accepts(word)
        models += good
        report['words'] += 1
    report['models'] += models
    report['programs'] += 1
    report['reduced'] += int(len(h.edges) < len(g.edges))
    report['covers_without_tours'] += int(observed['exists'] and not models)
    report['largest'] = max(report['largest'], g.nvertices)


DECLARATIONS = [
    *('NPFormal.CoverSearch.' + name for name in (
        'twice', 'exchange', 'start', 'choice_iff', 'closed', 'advance', 'grow_correct', 'explore_correct')),
    *('NPFormal.CoverMatching.' + name for name in (
        'forced', 'finish_sound', 'finish_failure', 'assign_sound', 'assign_failure', 'sound', 'complete')),
    *('NPFormal.CoverSupport.' + name for name in (
        'no_extra', 'reach_iff', 'used_iff', 'alternating_iff', 'support_iff', 'preserves')),
    *('NPFormal.CoverLayout.' + name for name in (
        'sub', 'symmetry', 'keeps', 'monotone', 'covers', 'necessary', 'least', 'included', 'distinct', 'minimum')),
    *('NPFormal.CoverTours.' + name for name in (
        'successor', 'tour', 'circular', 'masked', 'steps', 'cycles', 'paths', 'pinned', 'specified')),
    *('NPFormal.CoverWalks.' + name for name in (
        'line', 'loop', 'path_iff', 'cycle_iff', 'paths', 'cycles', 'optimize', 'append', 'counts')),
    *('NPFormal.CoverTable.' + name for name in ('computed', 'output', 'optimum')),
    'NPFormal.CoverProbes.packet',
]


def fixtures():
    plans, programs, tables = {}, {}, {}
    for row, q in terminal_inputs():
        key = (row['target'], q)
        plans.setdefault(row['atlas_id'], []).append(programs.setdefault(key, len(programs)))
    assert len(plans) == 25 and all(len(indices) == 3 for indices in plans.values())
    for key in examples():
        programs.setdefault(key, len(programs))
    for key in programs:
        case = packet(*key)
        tables.setdefault(case, len(tables))
    return plans, list(programs), list(tables)


def main():
    memory = limit_memory(1450)
    plans, programs, tables = fixtures()
    namespace = 'AuditedCoverSupport'
    report, observed = Counter(), {}
    with checked_build(
        ROOT, modules=('CoverProbes',), inputs=[*atlas.inputs(), 'research/atlas/covers/verify.py'],
        receipts=(), local_roots=(HERE, ROOT/'research/hamiltonian_cycle_paths',
                                  ROOT/'research/hamiltonian_cycle_destinations',
                                  ROOT/'research/native_hamiltonian_paths'),
        namespace=namespace, generated='import CoverProbes\n', declarations=DECLARATIONS,
    ) as (run, metadata), TemporaryDirectory(dir=ROOT/'tmp', prefix='atlas-covers-') as tmp:
        path = Path(tmp)/'graphs.json'
        path.write_text(json.dumps(tables), encoding='utf-8')
        calls = [f'  NPFormal.CoverProbes.replay "{path.resolve().as_posix()}"']
        for case, seen in zip(tables, run('import '+namespace, calls, 1), strict=True):
            check_table(case, seen, report)
            observed[case] = seen
        for kind, q in programs:
            check_program(kind, q, observed[packet(kind, q)], report)
    result = dict(successful=True, plans=plans, replay=report, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(report, len(plans), result['peak_job_commit_bytes'], flush=True)


if __name__ == '__main__':
    main()
