"""Audit all six triple contracts, including the complete five-vertex guard."""

import json
from itertools import combinations, product
from pathlib import Path

from np.families.boolean import TripleFormula, zero_certificate
from np.families.deletions import oracle_work
from np.formal.check_csp_routes import accepted, normalize, render, world_count
from np.formal.check_numeric_ilp import strict_equal
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.color_tables.verify import packet as prefix_packet
from np.research.graph_deletion.check_tight_cover import target_census
from np.research.graph_deletion.typed_routes import TARGETS
from np.research.graph_deletion.verify_fan import SAT_SOURCE
from np.research.lean_checked_replay import checked_build
from np.research.set_cover_ilp.verify import rows
from np.research.set_cover_ilp.verify_deletion_routes import PROBES as DELETION_PROBES
from np.routing import build_route, route_registry
from np.transforms.boolean import triple_to_cnf

from .routes import IMPORTS, KINDS, NAMESPACE, PROBE_IMPORTS, STEPS, generate, selected


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGES = tuple('NPFormal.TripleBridge.' + name for name in (
    'row_semantics', 'live_semantics', 'guard_unsat', 'narrow', 'solve', 'solveThree',
)) + ('NPFormal.TripleSizes.parameters',)
BOUNDS = ('NPFormal.TripleSizes.false_clause_minimum',
          'NPFormal.TripleMinimum.exact_local_minimum', 'NPFormal.TripleMinimum.canonical_attains')


def five_hypergraph(signed):
    return tuple(tuple((-1 if signed and i % 2 else 1) * x for x in reversed(c))
                 for i, c in enumerate(combinations(range(1, 6), 3)))


def samples(kind, direct=False):
    positive = 'positive' in kind
    exact = '1-in-' in kind
    data = [(0, ()), (3, ((1, 2 if positive else -2, 3),))]
    if direct:
        data += [(2, ()), (4, ((2, 3, 4), (2, 3, 4)))]
        if not positive or exact:
            data += [(1, ((1, 1, 1),)), (2, ((1, 1, 2),))]
        if not positive:
            data += [(2, ((1, -1, 2),)), (1, ((1, -1, 1),))]
        if not exact:
            k5 = five_hypergraph(not positive)
            data += [(5, k5), (5, k5[1:])]
    return [TripleFormula(n, tape, kind) for n, tape in data]


def packet(value):
    if isinstance(value, TripleFormula):
        return dict(n=value.nvars, kind=value.kind, clauses=list(map(list, value.clauses)))
    return prefix_packet(value)


def expected(identifier, source, steps, entry=None):
    built = build_reduction(identifier, source) if entry is not None else build_route(identifier, source)
    target = built.target
    assert target.size == built.predicted_size and count_factor(built) == 1
    if entry is not None:
        params = evaluate_formula(formula_spec(entry), entry, source)
        assert params == predict_parameters(entry, source) == target.parameters
    forward = rows(source, target, built.encode, built.decode)
    capacity = world_count(target)
    complete = capacity <= 256
    reverse = rows(target, source, built.decode, built.encode) if complete else []
    if complete:
        assert sorted([image, word, image] for word, image, _ in forward) == reverse
    return dict(route=identifier, source=packet(source), target=packet(target), factors=[1] * len(steps),
                source_worlds=world_count(source), target_worlds=capacity if complete else 0,
                complete=complete, forward=forward, reverse=reverse)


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
        words = {render(source, w): w for w in accepted(source)}
        assert {code for code, _, _ in row['forward']} == words.keys()
        images = set()
        for code, bitmap, restored in row['forward']:
            assert code == restored and len(bitmap) == target.slots and all(type(bit) is bool for bit in bitmap)
            mapped = tuple(bitmap[i] for i in slots)
            assert built.encode(words[code]) == mapped and built.decode(mapped) == words[code]
            images.add(mapped)
        assert len(row['forward']) == len(words) == len(images)
        pairs += len(images)
        if oracle_work(target, 40_000) <= 40_000:
            assert images == target_census(target, independent=True)
            complete += 1
    return dict(profiles=len(examples), completed_targets=complete, forward_pairs=pairs)


def exhaustive():
    cases = []
    for kind in KINDS:
        positive = 'positive' in kind
        distinct = positive and 'nae' in kind
        for n in range(4):
            alphabet = tuple(range(1, n + 1)) + (() if positive else tuple(range(-n, 0)))
            triples = tuple(c for c in product(alphabet, repeat=3) if not distinct or len(set(c)) == 3)
            cases.extend(TripleFormula(n, (c,), kind) for c in triples)
            cases.append(TripleFormula(n, (), kind))
        for c, d in product(((-1, -1, 2), (1, 1, -2), (1, 2, 2), (1, 1, 1), (2, 1, 2)), repeat=2):
            if not positive:
                cases.append(TripleFormula(2, (c, d), kind))
        cases.extend(samples(kind, direct=True)[-2:] if 'nae' in kind else ())
    # Missing each of the ten indexed supports, not only the first one.
    for flipped in (False, True):
        kind = 'nae-3sat' if flipped else 'positive-nae-3sat'
        k5 = five_hypergraph(flipped)
        for i in range(len(k5)):
            near = TripleFormula(5, k5[:i] + k5[i + 1:], kind)
            assert zero_certificate(near) is None and len(tuple(accepted(near))) == 2
            cases.append(near)
    stats = dict(profiles=len(cases), source_words=0, accepted_words=0, zero_counts=0,
                 repeated_guards=0, five_vertex_guards=0)
    for source in cases:
        built = triple_to_cnf(source, width_three=True)
        target = built.target
        words, images = set(accepted(source)), set(accepted(target))
        assert words == images
        assert {built.decode(built.encode(w)) for w in words} == words
        cert = zero_certificate(source)
        m = len(source.clauses)
        e = int(source.normalized and source.nvars > 0)
        shape = tuple(target.parameters[key] for key in ('n', 'm', 'L', 'k'))
        if cert:
            assert shape == (0, 1, 0, 0)
        else:
            assert shape == (source.nvars, (4 if source.exact_one else 2) * m + e,
                             (9 if source.exact_one else 6) * m + e, 3 if m else e)
        stats['source_words'] += world_count(source)
        stats['accepted_words'] += len(words)
        stats['zero_counts'] += not words
        stats['repeated_guards'] += cert == 'one-literal-triple'
        stats['five_vertex_guards'] += cert == 'complete-five-vertex-hypergraph'
    assert stats['repeated_guards'] > 0 and stats['five_vertex_guards'] == 4
    return stats


def main():
    memory = limit_memory(1450)
    data, catalogue = registry(), route_registry()
    module, (imports, ordinary_calls, deletion_calls), declarations, ids = generate(data, catalogue)
    routes = selected(catalogue)
    names = [*BRIDGES, *BOUNDS, *(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in declarations
                                 for suffix in ('', '_factor', '_witnesses'))]
    research = ROOT / 'research'
    local = ('color_tables', 'maxsat', 'steiner', 'cuts', 'quadratic', 'pseudo_boolean',
             'set_cover_ilp', 'dominating_set', 'graph_deletion')
    with checked_build(
        ROOT, modules=(*IMPORTS, *PROBE_IMPORTS), local_roots=(HERE, *(research / p for p in local)),
        inputs=('research/triples/verify.py', 'research/triples/routes.py', 'transforms/boolean.py',
                'families/boolean.py', 'encodings/boolean_sizes.py', 'formal/check_csp_routes.py'),
        receipts=('results/color-table-routes-lean.json',),
        namespace=NAMESPACE, generated=module, declarations=names,
    ) as (replay, metadata):
        graph_prelude = (f'import {NAMESPACE}\nimport TripleProbes\nimport Lean.Data.Json\n'
                         + SAT_SOURCE + DELETION_PROBES.replace(
                             'NPFormal.RegisteredCoverageDeletion', f'NPFormal.{NAMESPACE}'))
        observed_deletion = replay(graph_prelude, deletion_calls, 4)
        graph_stats = compare_deletions(observed_deletion, [
            (r, p) for r in routes if r['target'] in TARGETS for p in samples(r['source'])
        ])
        observed = replay(imports, ordinary_calls, 8)
        references = [expected(r['id'], p, r['steps']) for r in routes if r['target'] not in TARGETS
                      for p in samples(r['source'])]
        entries = {entry['id']: entry for entry in data['implementations']}
        direct = [expected(k, p, (k,), entries[k]) for k,(source,*_) in STEPS.items()
                  for p in samples(source, direct=True)]
        references.extend(direct)
        for row, reference in zip(observed, references, strict=True):
            try:
                strict_equal(normalize(row), reference)
            except AssertionError as mismatch:
                different = [key for key in reference if row.get(key) != reference[key]]
                raise AssertionError(f"Replay mismatch on {reference['route']} with {reference['source']}: "
                                     f"{different}") from mismatch
        checks = dict(ordinary_profiles=len(references), direct_profiles=len(direct),
                      completed_targets=sum(r['complete'] for r in references),
                      forward_pairs=sum(len(r['forward']) for r in references),
                      deletion=graph_stats, exhaustive=exhaustive())
    report = dict(successful=True, routes=ids, route_steps={r['id']: r['steps'] for r in routes},
                  replay=checks, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT / 'results/triple-routes-lean.json').write_text(
        json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8',
    )
    print(checks, flush=True)


if __name__ == '__main__':
    main()
