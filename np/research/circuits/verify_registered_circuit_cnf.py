"""Check the B07 gate, clause, and witness orders against the Python compiler."""

import json
from pathlib import Path

from np.families.deletions import oracle_work
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, recover_count
from np.registry import build_reduction, registry
from np.research.graph_deletion.check_tight_cover import target_census
from np.research.graph_deletion.verify_registered_routes import summarize
from np.research.lean_checked_replay import checked_build
from np.research.nae_reverse.routes import RAW
from np.research.set_matching.verify_registered_routes import code, data, words, world_size
from np.routing import build_route, route_registry

from .registered_circuit_cnf import IMPORTS, NAMESPACE, PROBE_IMPORTS, STEPS, TARGETS, fixtures, generate, selected


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGES = tuple('NPFormal.' + name for name in (
    'CircuitGateBlocks.raw_or_dimensions', 'CircuitGateBlocks.or_semantics', 'CircuitGateBlocks.or_value',
    'CircuitGateBlocks.and_value', 'CircuitGateCompiler.gate_value', 'CircuitSatCompiler.run_agrees',
    'CircuitSatCompiler.assertion_value', 'CircuitSatCompiler.output_width', 'CircuitSatCompiler.sat',
    'CircuitSatCompiler.three', 'CircuitCosts.or_shape', 'CircuitCosts.gate_shape', 'CircuitCosts.output_shape',
))
BOUNDS = tuple('NPFormal.CircuitReachability.' + name for name in ('closed', 'least', 'indices_minimum'))


def circuit_data(p):
    return dict(inputs=p.ninputs, gates=[[op, list(args)] for op,args in p.gates], output=p.output)


def inventory(identifier, built, steps, exhaustive=False, uniform=False):
    source, target = built.source, built.target
    factor = 2 if uniform else 1
    assert target.size == built.predicted_size and count_factor(built) == factor
    source_models = words(source)
    images = {}
    forward = []
    for w in source_models:
        first = built.encode(w)
        if uniform:
            assert not first[0]
            lifts = (first, tuple(not bit for bit in first))
        else:
            lifts = (first,)
        for tag, image in enumerate(lifts):
            assert target.accepts(image) and image not in images and built.decode(image) == w
            images[image] = (w, tag)
            a, b = code(source, w), code(target, image)
            forward.append([a, tag, b, a, int(image[0])] if uniform else [a, b, a])
    target_worlds = world_size(target)
    complete = target_worlds <= 256
    reverse = []
    if complete or exhaustive:
        target_models = words(target)
        assert set(images) == target_models and recover_count(built, len(target_models)) == len(source_models)
        if uniform and source_models:
            assert len(target_models) > len(source_models)
        for image in target_models:
            original, tag = images[image]
            w = built.decode(image)
            first = built.encode(w)
            restored = tuple(not bit for bit in first) if tag else first
            assert w == original and restored == image
            a, b = code(source, w), code(target, image)
            if complete:
                reverse.append([b, a, tag, b] if uniform else [b, a, b])
    return dict(route=identifier, source=circuit_data(source), target=data(target),
                factors=[2 if key in RAW else 1 for key in steps],
                source_worlds=world_size(source), target_worlds=target_worlds if complete else 0, complete=complete,
                forward=sorted(forward), reverse=sorted(reverse))


def graph_replay(observed, routes):
    stats = dict(profiles=0, completed_targets=0, forward_pairs=0)
    profiles = ((r, p) for r in routes for p in fixtures())
    for row, (route, p) in zip(observed, profiles, strict=True):
        built = build_route(route['id'], p)
        target = built.target
        assert row['route'] == route['id'] and row['source'] == circuit_data(p)
        assert row['bound'] == target.threshold and row['factors'] == [1] * len(route['steps'])
        (orders,), undirected, directed = row['shape']
        edges = [tuple(e) for e in (directed if target.arcs else undirected)]
        assert orders[int(target.arcs)] == target.graph.nvertices and tuple(sorted(edges)) == target.graph.edges
        positions = {edge:i for i,edge in enumerate(edges)}
        slots = [positions[e] for e in target.graph.edges] if target.arcs else range(target.slots)
        originals = {code(p,w):w for w in words(p)}
        assert sorted(start for start,_,_ in row['forward']) == sorted(originals)
        images = set()
        for start,bitmap,end in row['forward']:
            assert start == end and len(bitmap) == target.slots and all(type(bit) is bool for bit in bitmap)
            image = tuple(bitmap[i] for i in slots)
            assert image not in images and target.accepts(image)
            assert image == built.encode(originals[start]) and built.decode(image) == originals[start]
            images.add(image)
        if oracle_work(target, 40_000) <= 40_000:
            assert images == target_census(target, independent=True)
            stats['completed_targets'] += 1
        stats['profiles'] += 1
        stats['forward_pairs'] += len(images)
    return stats


def main():
    memory = limit_memory(1450)
    definitions, catalogue = registry(), route_registry()
    module, (prelude, ordinary, graph, direct, counted), names, ids = generate(definitions, catalogue)
    routes = selected(definitions, catalogue)
    counted_routes = selected(definitions, catalogue, counted=True)
    declarations = [*BRIDGES, *BOUNDS, *(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in names
                                         for suffix in ('', '_factor', '_witnesses'))]
    entries = {row['id']:row for row in definitions['implementations']}

    def direct_profiles():
        for key in STEPS:
            entry = entries[key]
            for p in fixtures(True):
                built = build_reduction(key, p)
                assert evaluate_formula(formula_spec(entry), entry, p) == predict_parameters(entry,p)
                assert predict_parameters(entry,p) == built.target.parameters
                yield inventory(key, built, [key], exhaustive=True)

    def route_profiles():
        for r in routes:
            if r['target'] not in TARGETS:
                for p in fixtures():
                    yield inventory(r['id'], build_route(r['id'], p), r['steps'])

    def counted_profiles():
        for r in counted_routes:
            for p in fixtures():
                yield inventory(r['id'], build_route(r['id'], p), r['steps'], uniform=True)

    local = ('set_matching','graph_deletion','triples','color_tables','maxsat','steiner','cuts','quadratic',
             'pseudo_boolean','set_cover_ilp','dominating_set','exact_one_reverse','nae_reverse')
    with checked_build(
        ROOT, modules=(*IMPORTS, *PROBE_IMPORTS), local_roots=(HERE, *(ROOT/'research'/p for p in local)),
        inputs=('research/circuits/registered_circuit_cnf.py','research/circuits/verify_registered_circuit_cnf.py',
                'encodings/functional.py','circuits.py'),
        receipts=('results/sat-circuit-lean.json',),
        namespace=NAMESPACE, generated=module, declarations=declarations,
    ) as (replay, metadata):
        def replay_groups(calls):
            for first in range(0, len(calls), 6):
                group = ['  let finite := finiteSamples.toOption.getD []',
                         '  let binary := binarySamples.toOption.getD []', *calls[first:first+6]]
                yield from replay(prelude, group, len(group))

        stats = dict(direct=summarize(replay_groups(direct), direct_profiles()),
                     exact=summarize(replay_groups(ordinary), route_profiles()),
                     graph_exact=graph_replay(replay_groups(graph), (r for r in routes if r['target'] in TARGETS)),
                     factor_two=summarize(replay_groups(counted), counted_profiles()))
    report = dict(successful=True, routes=ids, route_steps={r['id']:r['steps'] for r in routes}, replay=stats,
                  counted_routes=[r['id'] for r in counted_routes],
                  counted_steps={r['id']:r['steps'] for r in counted_routes},
                  memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/'results/circuit-cnf-lean.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n', encoding='utf-8')
    print(stats, flush=True)


if __name__ == '__main__':
    main()
