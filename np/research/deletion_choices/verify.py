"""Count raw deletion witnesses, check fixed prefixes and replay the Lean codec."""

from collections import Counter
from itertools import combinations, permutations, product
import json
from pathlib import Path

from np.families.deletion_views import cover_view
from np.families.deletions import GraphDeletion, KINDS, brute, oracle_work
from np.graphs import Graph
from np.lab import oracle_models
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.registry import registry
from np.research.lean_checked_replay import checked_build
from np.routing import build_path, route_registry
from np.testing.fixtures import boundary_examples
from . import routes

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULE = 'AuditedDeletionChoices'
RECEIPT = 'results/deletion-choices-lean.json'
INPUTS = (
    'research/deletion_choices/verify.py', 'research/deletion_choices/routes.py',
    'research/lean_route_build.py', 'research/graph_deletion/lean_replay.py',
    'research/graph_deletion/verify_fan.py', 'model.py', 'graphs.py', 'classic_sizes.py', 'formulas.py',
    'classic.py', 'lab.py', 'testing/fixtures.py', 'reductions.py', 'optimality/memory.py',
    'routing.py', 'registry.py', 'reductions.json', 'routes.json', 'reduction_formulas.json',
    *(p.relative_to(ROOT).as_posix() for p in sorted((ROOT/'fixtures').glob('*.json'))),
    *(p.relative_to(ROOT).as_posix() for folder in ('transforms', 'encodings', 'families')
      for p in sorted((ROOT/folder).glob('*.py'))),
)
DECLARATIONS = tuple('DeletionChoices.' + name for name in (
    'split_price power single decompose combine aggregate power_order lower '
    'pair_step exact_sharp sharp optimal Component.inside Component.excess Component.second '
    'Component.charge Component.minimum_cost eq_scan one_spec concrete realizes '
    'floor tight cons_iff step zero unrank codec attach decision join count_law contracts fromCNF unconstrained'
).split()) + ('NPFormal.DeletionCycleGraph.raw_complete', 'NPFormal.SupportCompression.modelEquiv')
LIMIT = 10000


def subsets(items):
    for n in range(len(items)+1):
        yield from combinations(items, n)


def graph_census():
    """Check all labelled simple graphs up to the stated order, including disconnected graphs."""
    stats = Counter()
    best = {}
    for kind in KINDS:
        directed = kind in (routes.DFVS, routes.FAS)
        for n in range(5 if directed else 7):
            pool = tuple((permutations if directed else combinations)(range(n), 2))
            for edges in subsets(pool):
                stats[kind] += 1
                q = GraphDeletion(Graph(n, edges, directed), 1, kind)
                if q.accepts((False,)*q.slots):
                    continue
                r = sum(1 for _ in brute(q))
                if r < 2:
                    continue
                opt = routes.block(r, kind)
                assert n >= opt.nvertices and len(edges) >= len(opt.edges)
                if (n, len(edges)) == (opt.nvertices, len(opt.edges)):
                    best.setdefault(kind, set()).add(r)
    for k in KINDS:
        hi = {routes.FVS: 6, routes.OCT: 5}.get(k, 4)
        assert best[k] == set(range(2, hi+1))
    return dict(graph_kind_pairs=sum(stats.values()), by_kind=dict(stats),
                attained={k: sorted(v) for k, v in best.items()})


def graph_inventory(q, radices):
    """Use only the graph and suggested cut points. Verify each cut point.

    A detached part must fail without a deletion. Every kernel solution
    within the remaining budget must be tight. These independent checks
    exclude both transfers of budget and unused slack.
    """
    sizes = [routes.block(r, q.kind).nvertices for r in radices]
    n = q.graph.nvertices - sum(sizes)
    assert n >= 0
    which = [0]*n
    starts = [0, n]
    for j, width in enumerate(sizes, 1):
        which.extend([j]*width)
        starts.append(starts[-1]+width)
    chunks = [[] for _ in starts[:-1]]
    for i, j in q.graph.edges:
        block = which[i]
        assert block == which[j]
        chunks[block].append((i-starts[block], j-starts[block]))
    graphs = [Graph(width, tuple(edges), q.graph.directed)
              for width, edges in zip([n, *sizes], chunks, strict=True)]
    core = GraphDeletion(graphs[0], q.threshold-len(sizes), q.kind)
    if oracle_work(core, LIMIT) <= LIMIT:
        words = tuple(brute(core))
    else:
        view = cover_view(core)
        assert view is not None, 'no verified cover decomposition'
        words = tuple(view.models(core.threshold))
    assert all(core.accepts(y) and sum(y) == core.threshold for y in words)
    parts = []
    for graph in graphs[1:]:
        part = GraphDeletion(graph, 1, q.kind)
        assert not part.accepts((False,)*part.slots)
        options = tuple(brute(part))
        assert options
        parts.append(options)
    return {tuple(bit for local in group for bit in local) for group in product(words, *parts)}


def inventory(r, source, stats):
    q = r.target
    stats['checks'] += 1
    assert r.predicted_size == q.size
    images = set()
    if r.counting == 'decision_only':
        for w in source:
            y = r.encode(w)
            assert q.accepts(y) and r.decode(y) in source and r.encode(r.decode(y)) == y
            images.add(y)
        stats['decision_loss'] += len(images) < len(source)
    else:
        d = count_factor(r)
        assert d in ((1,) if r.counting == 'bijective' else (2, 3))
        for w, t in product(source, range(d)):
            y = encode_with_tag(r, w, t)
            assert decode_with_tag(r, y) == (w, t) and y not in images
            images.add(y)
        assert recover_count(r, len(images)) == len(source)
        if source:
            stats[f'factor_{d}'] += 1
            assert (len(images) > len(source)) == (d > 1)
    assert bool(images) == bool(source)
    assert all(sum(y) == q.threshold for y in images)
    stats['words'] += len(images)
    if oracle_work(q, LIMIT) <= LIMIT:
        raw = set(brute(q))
        stats['raw'] += 1
        stats['raw_nonempty' if raw else 'raw_empty'] += 1
    else:
        raw = graph_inventory(q, r.metadata['radices'])
        stats['decomposed'] += 1
    assert raw == images
    stats['complete_inventories'] += 1


def prefixes(roster):
    stats = Counter()
    for ok in (False, True):
        inputs = boundary_examples(ok)
        for row in roster:
            src = inputs[row['source']]
            words = tuple(oracle_models(src))
            assert len(words) == int(ok)
            prefix = build_path(row['source'], row['prefix'], src)
            for mode in routes.CONTRACTS:
                r = routes.through_prefix(prefix, row['target'], contract=mode)
                assert (r.source_id, r.target_id) == (row['source'], row['target'])
                inventory(r, words, stats)
    return dict(stats)


def examples():
    yield from (CNF(a, ()) for a in range(8))
    yield CNF(0, ((),))
    yield CNF(6, ((), (3,), (2, -2)))
    yield CNF(5, ((-3,), (2, -2), (-3, -3)))
    yield CNF(4, ((1,), (-1,), (2, -2)))
    yield CNF(6, ((-2, 4), (4, -2), (1, -1), (-6, -6, -6)))
    yield CNF(7, ((-2, 4, -6), (-4, -6), (2,)))
    pairs = tuple(product((1, -1), (2, -2)))
    yield from (CNF(2, rows) for rows in subsets(((1,), (-1,), (2,), (-2,), *pairs)))
    yield from (CNF(3, rows) for rows in subsets(tuple(product((1, -1), (2, -2), (3, -3)))))


def boundaries():
    stats = Counter()
    for p in examples():
        stats['inputs'] += 1
        source = tuple(w for w in product((False, True), repeat=p.nvars) if p.accepts(w))
        for kind in KINDS:
            for contract in routes.CONTRACTS:
                inventory(routes.build(p, kind, contract=contract), source, stats)
    assert all(stats[k] for k in ('decision_loss', 'factor_1', 'factor_2', 'factor_3', 'raw_empty', 'raw_nonempty'))
    return dict(stats)


def probes(replay):
    ids = dict(zip(KINDS, ('forest', 'directedVertex', 'directedArc', 'odd'), strict=True))
    cases = list(product(KINDS, (*range(8), 8, 9, 31, 32, 63, 64), (False, True)))
    calls = [f'  DeletionChoices.probe .{ids[k]} {a} {str(s).lower()}' for k, a, s in cases]
    stats = Counter()
    for (kind, a, s), observed in zip(cases, replay(f'import {MODULE}', calls, 28), strict=True):
        mode = 'strict_division' if s else 'exact'
        rs, d = routes.plan(a, kind, mode)
        blocks = [routes.block(r, kind) for r in rs]
        parts = [(g.nvertices, g.edges) for g in blocks]
        r = routes.build(CNF(a, ()), kind, contract=mode)
        assert r.metadata['radices'] == rs and count_factor(r) == d
        words = []
        if a <= 7:
            for i, t in product(range(1 << a), range(d)):
                w = tuple(bool(i >> j & 1) for j in range(a))
                y = encode_with_tag(r, w, t)
                tape, pos = [], 0
                for part in blocks:
                    width = len(part.edges) if kind == routes.FAS else part.nvertices
                    tape.append([j for j in range(width) if y[pos+j]])
                    pos += width
                assert len(y) == pos
                words.append([tape, *decode_with_tag(r, y)])
        stats['profiles'] += 1
        stats['words'] += len(words)
        assert json.dumps(observed) == json.dumps([rs, d, parts, words]), (kind, a, s)
    return dict(stats)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required for exhaustive verification')
    memory = limit_memory(1450)
    roster = list(routes.consumers(registry(), route_registry()))
    assert roster and len(roster) == len({row['id'] for row in roster})
    with checked_build(ROOT, modules=('Probes',), inputs=INPUTS, receipts=(),
                       local_roots=(HERE, ROOT/'research/graph_deletion'),
                       namespace=MODULE, generated='import Probes\n',
                       declarations=DECLARATIONS) as (replay, metadata):
        comparison = probes(replay)
        print(comparison, flush=True)
        profiles = prefixes(roster)
        print(profiles, flush=True)
        small = boundaries()
        print(small, flush=True)
        census = graph_census()
        print(census, flush=True)
    report = dict(successful=True,
                  scope='Fixed bijective prefix and tight kernel. Minimize added vertices and edges '
                        'for detached one-deletion components. Competitors supply simple-cycle incidence. '
                        'Exact and strict products are structural, even for an unsatisfiable kernel. '
                        'Lean checks product witnesses. Physical flattening and Python agreement are finite.',
                  registered_consumers=roster, prefixes=profiles, boundaries=small, census=census,
                  replay=comparison, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
