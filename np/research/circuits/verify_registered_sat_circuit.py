"""Compare the B08 Lean layout and witness maps against Python and its exact routes."""

import json
from pathlib import Path

from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, recover_count
from np.registry import build_reduction, registry
from np.research.graph_deletion.verify_registered_routes import summarize
from np.research.lean_checked_replay import checked_build
from np.research.set_matching.verify_registered_routes import code, data, fixtures, words, world_size
from np.routing import build_route, route_registry

from .registered_sat_circuit import IMPORTS, NAMESPACE, PROBE_IMPORTS, STEPS, direct_fixtures, generate, selected


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGES = tuple('NPFormal.SatCircuitCompiler.' + name for name in (
    'core_well_formed', 'literal_value', 'clause_value', 'live_correct', 'reduction', 'three', 'dimensions',
))
BOUNDS = ('NPFormal.SatCircuitCompiler.negative_bank_minimum',)


def inventory(identifier, built, steps):
    source, target = built.source, built.target
    assert target.size == built.predicted_size and count_factor(built) == 1
    source_models = words(source)
    images = {}
    forward = []
    for w in source_models:
        image = built.encode(w)
        assert target.accepts(image) and image not in images and built.decode(image) == w
        images[image] = w
        a, b = code(source, w), code(target, image)
        forward.append([a, b, a])
    target_worlds = world_size(target)
    complete = target_worlds <= 256
    target_models = words(target)
    assert set(images) == target_models and recover_count(built, len(target_models)) == len(source_models)
    reverse = []
    for image in target_models:
        w = built.decode(image)
        assert w == images[image] and built.encode(w) == image
        a, b = code(source, w), code(target, image)
        if complete:
            reverse.append([b, a, b])
    target_data = dict(inputs=target.ninputs, gates=[[op, list(args)] for op,args in target.gates],
                       output=target.output)
    return dict(route=identifier, source=data(source), target=target_data, factors=[1] * len(steps),
                source_worlds=world_size(source), target_worlds=target_worlds if complete else 0, complete=complete,
                forward=sorted(forward), reverse=sorted(reverse))


def main():
    memory = limit_memory(1450)
    definitions, catalogue = registry(), route_registry()
    module, (prelude, ordinary, direct), names, ids = generate(definitions, catalogue)
    routes = selected(definitions, catalogue)
    declarations = [*BRIDGES, *BOUNDS, *(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in names
                                         for suffix in ('', '_factor', '_witnesses'))]
    entries = {row['id']:row for row in definitions['implementations']}

    def direct_profiles():
        for key, (domain,*_) in STEPS.items():
            entry = entries[key]
            for p in direct_fixtures(domain):
                built = build_reduction(key, p)
                assert evaluate_formula(formula_spec(entry), entry, p) == predict_parameters(entry,p)
                assert predict_parameters(entry,p) == built.target.parameters
                yield inventory(key, built, [key])

    def route_profiles():
        for r in routes:
            for p in fixtures(r['source']):
                yield inventory(r['id'], build_route(r['id'], p), r['steps'])

    local = ('set_matching','graph_deletion','triples','color_tables','maxsat','steiner','cuts','quadratic',
             'pseudo_boolean','set_cover_ilp','dominating_set','exact_one_reverse','nae_reverse')
    with checked_build(
        ROOT, modules=(*IMPORTS, *PROBE_IMPORTS), local_roots=(HERE, *(ROOT/'research'/p for p in local)),
        inputs=('research/circuits/registered_sat_circuit.py','research/circuits/verify_registered_sat_circuit.py',
                'encodings/boolean_sizes.py','families/boolean.py','transforms/boolean.py','model.py'),
        receipts=('results/matching-sm10-lean.json',),
        namespace=NAMESPACE, generated=module, declarations=declarations,
    ) as (replay, metadata):
        def replay_groups(calls):
            for first in range(0, len(calls), 6):
                group = ['  let finite := finiteSamples.toOption.getD []',
                         '  let binary := binarySamples.toOption.getD []', *calls[first:first+6]]
                yield from replay(prelude, group, len(group))

        stats = dict(direct=summarize(replay_groups(direct), direct_profiles()),
                     exact=summarize(replay_groups(ordinary), route_profiles()))
    report = dict(successful=True, routes=ids, route_steps={r['id']:r['steps'] for r in routes}, replay=stats,
                  memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/'results/sat-circuit-lean.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n', encoding='utf-8')
    print(stats, flush=True)


if __name__ == '__main__':
    main()
