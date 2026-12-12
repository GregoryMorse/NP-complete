"""Compare normalized QUBO coefficients, inverse maps and registered compositions."""

import json
from pathlib import Path

from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, recover_count
from np.registry import build_reduction, registry
from np.research.circuits import registered_circuit_cnf as circuit_cnf
from np.research.circuits.verify_registered_circuit_cnf import circuit_data
from np.research.graph_deletion.verify_registered_routes import summarize
from np.research.lean_checked_replay import checked_build
from np.research.set_matching.verify_registered_routes import code, data, fixtures, words, world_size
from np.routing import build_route, route_registry

from .registered_sat_qubo import IMPORTS, NAMESPACE, PROBE_IMPORTS, STEPS, direct_fixtures, generate, selected
from .verify import packet


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGES = tuple('NPFormal.' + name for name in (
    'QuadraticMonomials.eval_literal', 'QuadraticMonomials.eval_product',
    'QuadraticNormalize.ordered_pairs_sorted', 'QuadraticNormalize.ordered_pairs_nodup',
    'QuadraticNormalize.normalize_value', 'SatQuadraticTape.emit_valid', 'SatQuadraticTape.emit_dim',
    'SatQuadraticCompiler.energy', 'SatQuadraticCompiler.encode', 'SatQuadraticCompiler.decode',
    'SatQuadraticCompiler.variables', 'SatQuadraticCompiler.sat', 'SatQuadraticCompiler.three',
))
BOUNDS = ('NPFormal.QuadraticOrPenalty.coefficient_minimum','NPFormal.QuadraticOrPenalty.minima_attained')


def inventory(identifier, built, steps, exhaustive=False):
    source,target = built.source,built.target
    assert target.size == built.predicted_size and count_factor(built) == 1
    originals = words(source)
    images = {}
    forward = []
    for w in originals:
        lifted = built.encode(w)
        assert target.accepts(lifted) and lifted not in images and built.decode(lifted) == w
        images[lifted] = w
        a,b = code(source,w),code(target,lifted)
        forward.append([a,b,a])
    capacity = world_size(target)
    complete = capacity <= 256
    reverse = []
    if complete or exhaustive:
        accepted = words(target)
        assert set(images) == accepted and recover_count(built,len(accepted)) == len(originals)
        for lifted in accepted:
            w = built.decode(lifted)
            assert w == images[lifted] and built.encode(w) == lifted
            if complete:
                a,b = code(source,w),code(target,lifted)
                reverse.append([b,a,b])
    source_data = circuit_data(source) if hasattr(source,'ninputs') else data(source)
    return dict(route=identifier,source=source_data,target=packet(target),factors=[1]*len(steps),
                source_worlds=world_size(source),target_worlds=capacity if complete else 0,
                complete=complete,forward=sorted(forward),reverse=sorted(reverse))


def main():
    memory = limit_memory(1450)
    definitions,catalogue = registry(),route_registry()
    module,(prelude,ordinary,direct),names,ids = generate(definitions,catalogue)
    routes = selected(definitions,catalogue)
    declarations = [*BRIDGES,*BOUNDS,*(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in names
                                       for suffix in ('','_factor','_witnesses'))]
    entries = {row['id']:row for row in definitions['implementations']}

    def direct_profiles():
        for key,(source,*_) in STEPS.items():
            entry = entries[key]
            for p in direct_fixtures(source):
                built = build_reduction(key,p)
                assert evaluate_formula(formula_spec(entry),entry,p) == predict_parameters(entry,p)
                assert predict_parameters(entry,p) == built.target.parameters
                yield inventory(key,built,[key],exhaustive=True)

    def route_profiles():
        for r in routes:
            cases = circuit_cnf.fixtures() if r['source'] == circuit_cnf.CIRCUIT else fixtures(r['source'])
            for p in cases:
                yield inventory(r['id'],build_route(r['id'],p),r['steps'])

    local = ('circuits','set_matching','graph_deletion','triples','color_tables','maxsat','steiner','cuts',
             'pseudo_boolean','set_cover_ilp','dominating_set','exact_one_reverse','nae_reverse')
    with checked_build(
        ROOT, modules=(*IMPORTS,*PROBE_IMPORTS), local_roots=(HERE,*(ROOT/'research'/p for p in local)),
        inputs=('research/quadratic/registered_sat_qubo.py','research/quadratic/verify_registered_sat_qubo.py',
                'encodings/constraint_sizes.py','families/quadratic.py','transforms/constraints.py'),
        receipts=('results/circuit-cnf-lean.json','results/quadratic-or-penalty-lean.json'),
        namespace=NAMESPACE, generated=module, declarations=declarations,
    ) as (replay,metadata):
        def replay_groups(calls):
            for first in range(0,len(calls),6):
                group = ['  let finite := finiteSamples.toOption.getD []',
                         '  let binary := binarySamples.toOption.getD []',*calls[first:first+6]]
                yield from replay(prelude,group,len(group))

        stats = dict(direct=summarize(replay_groups(direct),direct_profiles()),
                     exact=summarize(replay_groups(ordinary),route_profiles()))
    report = dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in routes},replay=stats,
                  memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/'results/sat-qubo-lean.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
