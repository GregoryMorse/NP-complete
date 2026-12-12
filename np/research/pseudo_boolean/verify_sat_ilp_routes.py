"""Cross-check L01 signed rows, field sizes, witnesses and compositions."""

import json
from itertools import product
from pathlib import Path

from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.circuits import registered_circuit_cnf as circuit_cnf
from np.research.color_tables.registered_sat_palette import direct_fixtures
from np.research.color_tables.verify_registered_sat_palette import color_packet
from np.research.graph_deletion.verify_registered_routes import summarize
from np.research.lean_checked_replay import checked_build
from np.research.set_matching.verify_registered_routes import code, fixtures, words, world_size
from np.routing import build_route, route_registry

from .sat_ilp_routes import IMPORTS, NAMESPACE, PROBE_IMPORTS, STEPS, generate, selected


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROOFS = tuple('NPFormal.SatILP.' + name for name in (
    'semantics','sat','three','row_entry','dimensions','field_minima',
))


def inventory(identifier, built, steps, direct=False):
    source,target = built.source,built.target
    assert target.size == built.predicted_size and count_factor(built) == 1
    images = {}
    forward = []
    for w in words(source):
        image = built.encode(w)
        assert target.accepts(image) and image not in images and built.decode(image) == w
        images[image] = w
        a = code(source,w)
        forward.append([a,code(target,image),a])
    complete = target.nvars <= 8
    reverse = []
    if complete or direct:
        accepted = {w for w in product((False,True),repeat=target.nvars) if target.accepts(w)}
        assert set(images) == accepted
        for w in accepted:
            src = built.decode(w)
            assert images[w] == src and built.encode(src) == w
            if complete:
                a = code(target,w)
                reverse.append([a,code(source,src),a])
    return dict(route=identifier,source=color_packet(source),target=color_packet(target),factors=[1]*len(steps),
                source_worlds=world_size(source),target_worlds=2**target.nvars if complete else 0,
                complete=complete,forward=sorted(forward),reverse=sorted(reverse))


def main():
    memory = limit_memory(1450)
    definitions,catalogue = registry(),route_registry()
    module,(prelude,ordinary,direct),names,ids = generate(definitions,catalogue)
    routes = selected(definitions,catalogue)
    declarations = [*PROOFS,*(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in names
                             for suffix in ('','_factor','_witnesses'))]
    entries = {row['id']:row for row in definitions['implementations']}

    def direct_profiles():
        for key,(domain,*_) in STEPS.items():
            entry = entries[key]
            for p in direct_fixtures(domain):
                built = build_reduction(key,p)
                assert evaluate_formula(formula_spec(entry),entry,p) == predict_parameters(entry,p)
                assert predict_parameters(entry,p) == built.target.parameters
                yield inventory(key,built,[key],direct=True)

    def route_profiles():
        for r in routes:
            cases = circuit_cnf.fixtures() if r['source'] == circuit_cnf.CIRCUIT else fixtures(r['source'])
            for p in cases:
                yield inventory(r['id'],build_route(r['id'],p),r['steps'])

    local = ('quadratic','circuits','set_matching','graph_deletion','triples','maxsat','steiner','cuts','color_tables',
             'set_cover_ilp','dominating_set','exact_one_reverse','nae_reverse')
    with checked_build(
        ROOT, modules=(*IMPORTS,*PROBE_IMPORTS), local_roots=(HERE,*(ROOT/'research'/p for p in local)),
        inputs=('research/pseudo_boolean/sat_ilp_routes.py','research/pseudo_boolean/verify_sat_ilp_routes.py',
                'classic.py','classic_sizes.py'),
        receipts=('results/sat-palette-lean.json',),
        namespace=NAMESPACE, generated=module, declarations=declarations,
    ) as (replay,metadata):
        def replay_groups(calls):
            for start in range(0,len(calls),6):
                group = ['  let finite := finiteSamples.toOption.getD []',
                         '  let binary := binarySamples.toOption.getD []',*calls[start:start+6]]
                yield from replay(prelude,group,len(group))

        stats = dict(direct=summarize(replay_groups(direct),direct_profiles()),
                     exact=summarize(replay_groups(ordinary),route_profiles()))
    report = dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in routes},replay=stats,
                  memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/'results/sat-ilp-routes-lean.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
