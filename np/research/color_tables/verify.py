"""Verify the original edge tables and the minimum edge-local table layout."""

from itertools import combinations, product
import json
from math import prod
from pathlib import Path

from np.families.color_lists import ListColoring3, Precoloring3, color_lists
from np.families.deletions import oracle_work
from np.families.steiner import SteinerTree
from np.formal.check_csp_routes import accepted, normalize, render, world_count
from np.formal.check_numeric_ilp import strict_equal
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.graphs import Graph
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.graph_deletion.check_tight_cover import target_census
from np.research.graph_deletion.typed_routes import TARGETS
from np.research.graph_deletion.verify_fan import SAT_SOURCE
from np.research.lean_checked_replay import checked_build
from np.research.maxsat.verify import packet as prefix_packet
from np.research.set_cover_ilp.verify_deletion_routes import PROBES as DELETION_PROBES
from np.routing import build_route, route_registry
from np.transforms.graph_maps import lists_to_csp

from .compact import compact_lists_to_csp
from .routes import IMPORTS, NAMESPACE, PROBE_IMPORTS, SOURCES, STEPS, generate, selected


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGES = tuple('NPFormal.ColorTableBridge.' + name for name in (
    'normalized', 'binary', 'typed', 'semantics', 'preLists_iff', 'toBinary', 'preToBinary',
))
BOUNDS = tuple('NPFormal.ColorTableBounds.' + name for name in (
    'rows_count', 'edge_profile', 'compact_local', 'local_minimum',
)) + tuple('NPFormal.ColorLocalMinimum.' + name for name in (
    'optimal_exact', 'minimal_table', 'measure_monotone', 'minimum_sum',
)) + tuple('NPFormal.ColorLocalEmission.' + name for name in ('reduction', 'preReduction', 'semantics'))
LISTS, PRE = SOURCES
EMPTY, POINT = Graph(0, (), False), Graph(1, (), False)
EDGE, TRIANGLE = Graph(2, ((0, 1),), False), Graph(3, ((0, 1), (0, 2), (1, 2)), False)
ORDINARY = {
    LISTS: (ListColoring3(EMPTY, ()), ListColoring3(POINT, ((),)),
            ListColoring3(EDGE, ((0, 2), (1, 2)))),
    PRE: (Precoloring3(EMPTY), Precoloring3(EDGE, ((0, 2), (1, 2))),
          Precoloring3(EDGE, ((0, 2),))),
}
DIRECT = {
    LISTS: (*ORDINARY[LISTS], ListColoring3(EDGE, ((0,), (1, 2))),
            ListColoring3(EDGE, ((2,), (2,))), ListColoring3(TRIANGLE, ((0, 1, 2),) * 3),
            ListColoring3(EDGE, ((), (0, 2)))),
    PRE: (*ORDINARY[PRE], Precoloring3(EDGE, ((0, 2), (1, 1))), Precoloring3(POINT),
          Precoloring3(TRIANGLE)),
}


def packet(value):
    if isinstance(value, (ListColoring3, Precoloring3)):
        fields = dict(n=value.graph.nvertices, edges=list(map(list, value.graph.edges)))
        if isinstance(value, ListColoring3):
            return fields | dict(lists=list(map(list, value.lists)))
        return fields | dict(fixed=list(map(list, value.fixed)))
    if isinstance(value, SteinerTree):
        keys = ('n_v', 'm_e', 'r', 'B', 'b_w', 'b_B', 'integer_payload_bits', 'witness_bits')
        return {key: value.parameters[key] for key in keys} | dict(
            edges=list(map(list, value.graph.edges)), weights=list(value.weights),
            terminals=list(value.terminals),
        )
    return prefix_packet(value)


def source_words(source):
    return (w for w in product(*color_lists(source)) if source.accepts(w))


def expected(identifier, source, steps, entry=None):
    if identifier.startswith('compact-'):
        built = compact_lists_to_csp(source, source_id=identifier.removeprefix('compact-'))
    elif entry is not None:
        built = build_reduction(identifier, source)
        params = evaluate_formula(formula_spec(entry), entry, source)
        assert params == predict_parameters(entry, source) == built.target.parameters
    else:
        built = build_route(identifier, source)
    target = built.target
    assert target.size == built.predicted_size and count_factor(built) == 1
    forward = []
    for word in source_words(source):
        lifted = built.encode(word)
        assert target.accepts(lifted) and built.decode(lifted) == word
        forward.append([list(word), render(target, lifted), list(word)])
    capacity = world_count(target)
    complete = capacity <= 256
    reverse = []
    if complete:
        for word in accepted(target):
            original = built.decode(word)
            assert source.accepts(original) and built.encode(original) == word
            reverse.append([render(target, word), list(original), render(target, word)])
        assert sorted([image, word, image] for word, image, _ in forward) == sorted(reverse)
    return dict(route=identifier, source=packet(source), target=packet(target), factors=[1] * len(steps),
                source_worlds=prod(map(len, color_lists(source))), target_worlds=capacity if complete else 0,
                complete=complete, forward=sorted(forward), reverse=sorted(reverse))


def compare_deletions(observed, examples):
    complete = pairs = 0
    for row, (route, source) in zip(observed, examples, strict=True):
        assert row['route'] == route['id'] and row['source'] == packet(source)
        built = build_route(route['id'], source)
        target = built.target
        assert built.predicted_size == target.size and count_factor(built) == 1
        assert row['factors'] == [1] * len(route['steps']) and row['bound'] == target.threshold
        (orders,), undirected, directed = row['shape']
        edges = [tuple(edge) for edge in (directed if target.arcs else undirected)]
        assert orders[int(target.arcs)] == target.graph.nvertices and tuple(sorted(edges)) == target.graph.edges
        edge_order = {edge: i for i, edge in enumerate(edges)}
        slots = [edge_order[e] for e in target.graph.edges] if target.arcs else list(range(target.slots))
        words = set(source_words(source))
        assert {tuple(word) for word, _, _ in row['forward']} == words
        images = set()
        for word, bitmap, restored in row['forward']:
            assert word == restored and len(bitmap) == target.slots and all(type(bit) is bool for bit in bitmap)
            mapped = tuple(bitmap[i] for i in slots)
            assert built.encode(tuple(word)) == mapped and built.decode(mapped) == tuple(word)
            images.add(mapped)
        assert len(row['forward']) == len(words) == len(images)
        pairs += len(images)
        if oracle_work(target, 40_000) <= 40_000:
            assert images == target_census(target, independent=True)
            complete += 1
    return dict(profiles=len(examples), completed_targets=complete, forward_pairs=pairs)


def exhaustive():
    palettes = tuple(tuple(a for a in range(3) if mask & (1 << a)) for mask in range(8))
    stats = dict(profiles=0, list_profiles=0, precolor_profiles=0, words=0, positive=0,
                 zero_counts=0, shrinking=0, deleted_tables=0, deleted_tuples=0,
                 saved_table_payload_bits=0, nullary_tables=0, unary_tables=0)
    for n in range(4):
        possible = tuple(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            graph = Graph(n, tuple(e for i, e in enumerate(possible) if mask & (1 << i)), False)
            for kind, choices in ((LISTS, product(palettes, repeat=n)), (PRE, product((None, 0, 1, 2), repeat=n))):
                for values in choices:
                    if kind == LISTS:
                        source = ListColoring3(graph, values)
                    else:
                        source = Precoloring3(graph, tuple((i, c) for i, c in enumerate(values) if c is not None))
                    domains = color_lists(source)
                    original = lists_to_csp(source, source_id=kind)
                    shrunk = compact_lists_to_csp(source, source_id=kind)
                    witness = set(source_words(source))
                    assert witness == set(accepted(original.target)) == set(accepted(shrunk.target))
                    assert {shrunk.decode(shrunk.encode(w)) for w in witness} == witness
                    assert shrunk.target.domains == original.target.domains == domains
                    overlaps = tuple((a, b) for a, b in graph.edges if set(domains[a]) & set(domains[b]))
                    before, after = original.target.parameters, shrunk.target.parameters
                    for target, kept, packed in ((original.target, graph.edges, False),
                                                  (shrunk.target, overlaps, True)):
                        profile = []
                        for a, b in kept:
                            d, e = len(domains[a]), len(domains[b])
                            tuples = d * e - len(set(domains[a]) & set(domains[b]))
                            if packed and d == e == 1:
                                scope = ()
                            elif packed and d == 1:
                                scope = (b,)
                            elif packed and e == 1:
                                scope = (a,)
                            else:
                                scope = (a, b)
                            profile.append((scope, tuples))
                        assert [(s, len(r)) for s, r in target.tables] == profile
                        sizes = target.parameters
                        assert (sizes['c'], sizes['I'], sizes['T'], sizes['table_entries']) == (
                            len(kept), sum(len(s) for s, _ in profile),
                            sum(q for _, q in profile), sum(len(s) * q for s, q in profile),
                        )
                    assert all(after[k] <= before[k] for k in ('c', 'I', 'T', 'r_max', 'table_entries',
                                                                 'table_payload_bits'))
                    stats['profiles'] += 1
                    stats['list_profiles' if kind == LISTS else 'precolor_profiles'] += 1
                    stats['words'] += prod(map(len, domains))
                    stats['positive'] += len(witness)
                    stats['zero_counts'] += not witness
                    saved = before['c'] - after['c']
                    stats['shrinking'] += after['table_payload_bits'] < before['table_payload_bits']
                    stats['deleted_tables'] += saved
                    stats['deleted_tuples'] += before['T'] - after['T']
                    stats['saved_table_payload_bits'] += before['table_payload_bits'] - after['table_payload_bits']
                    stats['nullary_tables'] += sum(not scope for scope, _ in shrunk.target.tables)
                    stats['unary_tables'] += sum(len(scope) == 1 for scope, _ in shrunk.target.tables)
    assert 0 < stats['shrinking'] < stats['profiles']
    return stats


def main():
    memory = limit_memory(1450)
    data, catalogue = registry(), route_registry()
    module, (imports, ordinary_calls, deletion_calls), declarations, ids = generate(data, catalogue)
    routes = selected(catalogue)
    audited = [*BRIDGES, *BOUNDS, *(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in declarations
                                    for suffix in ('', '_factor', '_witnesses'))]
    research = ROOT / 'research'
    local = ('maxsat', 'steiner', 'cuts', 'quadratic', 'pseudo_boolean', 'set_cover_ilp',
             'dominating_set', 'graph_deletion')
    with checked_build(
        ROOT, modules=(*IMPORTS, *PROBE_IMPORTS), local_roots=(HERE, *(research / p for p in local)),
        inputs=('research/color_tables/verify.py', 'research/color_tables/routes.py',
                'research/color_tables/compact.py', 'transforms/graph_maps.py',
                'families/color_lists.py', 'families/coloring.py', 'families/csp.py',
                'encodings/graph_map_sizes.py', 'research/set_cover_ilp/verify_deletion_routes.py'),
        receipts=('results/maxsat-routes-lean.json', 'results/steiner-routes-lean.json'),
        namespace=NAMESPACE, generated=module, declarations=audited,
    ) as (replay, metadata):
        graph_prelude = (f'import {NAMESPACE}\nimport ColorTableProbes\nimport Lean.Data.Json\n'
                         + SAT_SOURCE + DELETION_PROBES.replace(
            'NPFormal.RegisteredCoverageDeletion', f'NPFormal.{NAMESPACE}',
        ))
        graph_records = replay(graph_prelude, deletion_calls, 2)
        graph_stats = compare_deletions(graph_records, [
            (r, p) for r in routes if r['target'] in TARGETS for p in ORDINARY[r['source']]
        ])
        observed = replay(imports, ordinary_calls, 4)
        entries = {entry['id']: entry for entry in data['implementations']}
        reference = [expected(r['id'], p, r['steps']) for r in routes if r['target'] not in TARGETS
                     for p in ORDINARY[r['source']]]
        for compact in (False, True):
            for kind, sources in DIRECT.items():
                identifier = f'{"compact" if compact else "GM04"}-{kind}'
                reference.extend(expected(identifier, p, (identifier,), entries.get(identifier)) for p in sources)
        for row, model in zip(observed, reference, strict=True):
            try:
                strict_equal(normalize(row), model)
            except AssertionError as mismatch:
                different = [key for key in model if row.get(key) != model[key]]
                raise AssertionError(f"Replay mismatch on {model['route']} with {model['source']}: "
                                     f"{different}") from mismatch
        checks = dict(ordinary_profiles=len(reference), direct_profiles=2 * sum(map(len, DIRECT.values())),
                      completed_targets=sum(r['complete'] for r in reference),
                      forward_pairs=sum(len(r['forward']) for r in reference),
                      deletion=graph_stats, exhaustive=exhaustive())
    report = dict(successful=True, routes=ids, route_steps={r['id']: r['steps'] for r in routes},
                  replay=checks, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    output = ROOT / 'results/color-table-routes-lean.json'
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    print(checks, flush=True)


if __name__ == '__main__':
    main()
