"""Replay typed graph deletion encoders and their registered route witnesses."""

import json
from pathlib import Path

from np.families.deletions import GraphDeletion, oracle_work
from np.formal.check_csp_routes import normalize
from np.formal.check_numeric_ilp import strict_equal
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, recover_count
from np.registry import build_reduction, registry
from np.research.lean_checked_replay import checked_build
from np.research.nae_reverse.routes import RAW
from np.research.nae_reverse.verify import code, samples, words, world_size
from np.research.set_cover_ilp.verify_deletion_routes import PROBES
from np.research.triples.verify import packet
from np.routing import build_route, route_registry

from .check_tight_cover import target_census
from .registered_routes import (
    DFVS, IMPORTS, KINDS, NAMESPACE, PROBE_IMPORTS, declarations, generate, graph_samples,
    selected, selected_counted,
)
from .typed_routes import TARGETS
from .verify_fan import SAT_SOURCE


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGES = tuple('NPFormal.' + name for name in (
    'DeletionRegisteredCompiler.decision_iff', 'DeletionRegisteredCompiler.selection_agrees',
    'DeletionRegisteredCompiler.reduction', 'DeletionReciprocalCompiler.arc_mem',
    'DeletionReciprocalCompiler.base_membership', 'DeletionReciprocalCompiler.exact_relation',
    'DeletionReciprocalCompiler.reduction', 'DeletionReciprocalCompiler.parameters',
))
BOUNDS = tuple('NPFormal.' + name for name in (
    'DeletionReciprocalCompiler.arc_count', 'DeletionReciprocalCompiler.required_arc',
    'DeletionReciprocalCompiler.arc_minimum', 'DeletionMeasuredChoice.minimum',
))


def sources(kind, direct=False):
    return graph_samples(kind, direct) if kind in KINDS else samples(kind, direct)


def data(instance):
    if isinstance(instance, GraphDeletion):
        return dict(kind=instance.kind, n=instance.graph.nvertices, bound=instance.threshold,
                    edges=[list(e) for e in instance.graph.edges])
    return packet(instance)


def expected(identifier, built, steps, uniform=False):
    source, target = built.source, built.target
    factor = 2 if uniform else 1
    assert target.size == built.predicted_size and count_factor(built) == factor
    accepted = set(words(source))
    mapping = {}
    forward = []
    for w in accepted:
        canonical = built.encode(w)
        if uniform:
            assert not canonical[0]
            images = (canonical, tuple(not bit for bit in canonical))
        else:
            images = (canonical,)
        for tag, image in enumerate(images):
            recovered = built.decode(image)
            assert target.accepts(image) and recovered == w and image not in mapping
            mapping[image] = (w, tag)
            current, transformed, back = code(source, w), code(target, image), code(source, recovered)
            forward.append([current, tag, transformed, back, int(image[0])] if uniform else
                           [current, transformed, back])
    capacity = world_size(target)
    complete = capacity <= 256
    reverse = []
    if complete:
        models = set(words(target))
        assert models == set(mapping) and recover_count(built, len(models)) == len(accepted)
        for image in models:
            restored, tag = mapping[image]
            original = built.decode(image)
            assert original == restored
            first = built.encode(original)
            lifted = tuple(not bit for bit in first) if tag else first
            assert lifted == image
            target_code, original_code, lifted_code = code(target, image), code(source, original), code(target, lifted)
            reverse.append([target_code, original_code, tag, lifted_code] if uniform else
                           [target_code, original_code, lifted_code])
    return dict(route=identifier, source=data(source), target=data(target),
                factors=[2 if s in RAW else 1 for s in steps],
                source_worlds=world_size(source), target_worlds=capacity if complete else 0,
                complete=complete, forward=sorted(forward), reverse=sorted(reverse))


def replay_graphs(records, rows):
    stats = dict(profiles=0, completed_targets=0, forward_pairs=0)
    cases = ((r, source) for r in rows for source in sources(r['source']))
    for observed, (r, source) in zip(records, cases, strict=True):
        built = build_route(r['id'], source)
        target = built.target
        assert observed['route'] == r['id'] and observed['source'] == data(source)
        assert observed['bound'] == target.threshold and observed['factors'] == [1] * len(r['steps'])
        (orders,), undirected, directed = observed['shape']
        edges = [tuple(e) for e in (directed if target.arcs else undirected)]
        assert orders[int(target.arcs)] == target.graph.nvertices and tuple(sorted(edges)) == target.graph.edges
        locations = {edge: i for i,edge in enumerate(edges)}
        slots = [locations[edge] for edge in target.graph.edges] if target.arcs else range(target.slots)
        source_words = {code(source, w): w for w in words(source)}
        assert {k for k,_,_ in observed['forward']} == source_words.keys()
        assert len(observed['forward']) == len(source_words)
        targets = set()
        for start, bitmap, restored in observed['forward']:
            assert start == restored and all(type(bit) is bool for bit in bitmap) and len(bitmap) == target.slots
            image = tuple(bitmap[i] for i in slots)
            assert target.accepts(image) and built.encode(source_words[start]) == image
            assert built.decode(image) == source_words[start] and image not in targets
            targets.add(image)
        if oracle_work(target, 40_000) <= 40_000:
            assert targets == target_census(target, independent=True)
            stats['completed_targets'] += 1
        stats['profiles'] += 1
        stats['forward_pairs'] += len(targets)
    return stats


def direct_models(registry_data):
    entries = {e['id']: e for e in registry_data['implementations']}
    steps = declarations(registry_data)
    steps[DFVS] = ('3sat',)
    for key, (kind, *_) in steps.items():
        entry = entries[key]
        for source in sources(kind, True):
            built = build_reduction(key, source)
            formula = evaluate_formula(formula_spec(entry), entry, source)
            assert formula == predict_parameters(entry, source) == built.target.parameters
            yield expected(key, built, [key])


def summarize(observed, expected_rows):
    stats = dict(profiles=0, completed_targets=0, forward_pairs=0)
    for a, b in zip(observed, expected_rows, strict=True):
        normalized = normalize(a)
        try:
            strict_equal(normalized, b)
        except AssertionError as mismatch:
            keys = [k for k in b if normalized.get(k) != b[k]]
            raise AssertionError(f"{b['route']} with {b['source']}: {keys}") from mismatch
        stats['profiles'] += 1
        stats['completed_targets'] += b['complete']
        stats['forward_pairs'] += len(b['forward'])
    return stats


def main():
    memory = limit_memory(1450)
    definitions, catalogue = registry(), route_registry()
    module, (ordinary, graph, counted, direct), names, ids = generate(definitions, catalogue)
    chosen, uniform = selected(definitions, catalogue), selected_counted(definitions, catalogue)
    axioms = [*BRIDGES, *BOUNDS, *(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in names
                                  for suffix in ('', '_factor', '_witnesses'))]
    imports = (f'import {NAMESPACE}\n' + ''.join(f'import {name}\n' for name in PROBE_IMPORTS) +
               SAT_SOURCE + PROBES.replace('NPFormal.RegisteredCoverageDeletion', f'NPFormal.{NAMESPACE}'))
    local = ('triples', 'color_tables', 'maxsat', 'steiner', 'cuts', 'quadratic', 'pseudo_boolean',
             'set_cover_ilp', 'dominating_set', 'exact_one_reverse', 'nae_reverse')
    with checked_build(
        ROOT, modules=(*IMPORTS, *PROBE_IMPORTS), local_roots=(HERE, *(ROOT/'research'/p for p in local)),
        inputs=('research/graph_deletion/registered_routes.py','research/graph_deletion/verify_registered_routes.py',
                'research/set_cover_ilp/verify_deletion_routes.py','research/graph_deletion/check_tight_cover.py',
                'encodings/deletion_sizes.py','encodings/deletion_cnf.py','transforms/deletions.py',
                'encodings/local_tuples.py','encodings/deletion_layout.py','families/deletions.py',
                'families/deletion_views.py','graphs.py','routing.py','reductions.json','routes.json',
                'reduction_formulas.json','research/graph_deletion/verify_measured_fallback.py'),
        receipts=('results/nae-positive-routes-lean.json',
                  'results/exact-one-positive-routes-lean.json'),
        namespace=NAMESPACE, generated=module, declarations=axioms,
    ) as (replay, metadata):
        setup = ('  let finite := finiteSamples.toOption.getD []',
                 '  let binary := binarySamples.toOption.getD []')

        def replay_groups(calls):
            for start in range(0,len(calls),6):
                group = [*setup, *calls[start:start+6]]
                yield from replay(imports, group, len(group))

        def routes_as_models(rows, factor_two=False):
            for r in rows:
                fixtures = graph_samples(r['source'], counted=True) if factor_two else sources(r['source'])
                for source in fixtures:
                    yield expected(r['id'], build_route(r['id'], source), r['steps'], factor_two)

        stats = dict(
            direct=summarize(replay_groups(direct), direct_models(definitions)),
            exact=summarize(replay_groups(ordinary), routes_as_models(r for r in chosen if r['target'] not in TARGETS)),
            graph_exact=replay_graphs(replay_groups(graph), (r for r in chosen if r['target'] in TARGETS)),
            factor_two=summarize(replay_groups(counted), routes_as_models(uniform, True)),
        )
    report = dict(successful=True, routes=ids, route_steps={r['id']: r['steps'] for r in chosen},
                  counted_routes=[r['id'] for r in uniform], counted_steps={r['id']: r['steps'] for r in uniform},
                  replay=stats, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/'results/graph-deletion-registered-routes-lean.json').write_text(
        json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
