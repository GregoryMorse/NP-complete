"""Replay ordinary and six-tag graph-coloring routes against the registry."""

import json
from pathlib import Path

from np.families.coloring import coloring_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, recover_count
from np.registry import registry
from np.research.circuits import registered_circuit_cnf as circuit_cnf
from np.research.graph_deletion.verify_registered_routes import summarize
from np.research.lean_checked_replay import checked_build
from np.research.set_matching.verify_registered_routes import code, fixtures, words, world_size
from np.routing import build_route, route_registry

from .palette_count_routes import IMPORTS, NAMESPACE, PROBE_IMPORTS, generate, selected
from .verify_palette_layout import PHASE, TAGS
from .verify_registered_sat_palette import color_packet


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def inventory(route, p, counted):
    built = build_route(route['id'],p)
    target = built.target
    factor = 6 if counted else 1
    assert target.size == built.predicted_size and count_factor(built) == factor
    originals = words(p)
    forward,reverse = [],[]
    images = {}
    for w in originals:
        plain = built.encode(w)
        tags = TAGS if counted else TAGS[:1]
        x = code(p,w)
        for j,tag in enumerate(tags):
            image = tuple(tag[c] for c in plain)
            assert image not in images and target.accepts(image) and built.decode(image) == w
            if counted:
                assert TAGS[j] == image[:3]
            forward.append([x,j,list(image),x,j] if counted else [x,list(image),x])
            images[image] = (x,j)
    complete = target.graph.nvertices <= 5
    if complete:
        found = set(coloring_models(target))
        assert found == set(images) and recover_count(built,len(found))*factor == len(found)
        reverse = [[list(w),images[w][0],images[w][1],list(w)] if counted
                   else [list(w),images[w][0],list(w)] for w in found]
    return dict(route=route['id'],source=color_packet(p),target=dict(n=target.graph.nvertices,
                edges=list(map(list,target.graph.edges))),factors=[1]*(len(route['steps'])-1)+[factor],
                source_worlds=world_size(p),target_worlds=3**target.graph.nvertices if complete else 0,
                complete=complete,forward=sorted(forward),reverse=sorted(reverse))


def main():
    memory = limit_memory(1450)
    definitions,catalogue = registry(),route_registry()
    module,(prelude,ordinary,raw),names,count_names,ids = generate(definitions,catalogue)
    routes = selected(definitions,catalogue)
    counted = selected(definitions,catalogue,counted=True)
    declarations = [*PHASE,*(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in (*names,*count_names)
                              for suffix in ('','_factor','_witnesses'))]

    def profiles(records, mode):
        for route in records:
            cases = circuit_cnf.fixtures() if route['source'] == circuit_cnf.CIRCUIT else fixtures(route['source'])
            for p in cases:
                yield inventory(route,p,mode)

    local = ('quadratic','circuits','set_matching','graph_deletion','triples','maxsat','steiner','cuts',
             'pseudo_boolean','set_cover_ilp','dominating_set','exact_one_reverse','nae_reverse')
    with checked_build(
        ROOT, modules=(*IMPORTS,*PROBE_IMPORTS), local_roots=(HERE,*(ROOT/'research'/p for p in local)),
        inputs=('research/color_tables/palette_count_routes.py','research/color_tables/verify_palette_count_routes.py'),
        receipts=('results/sat-palette-lean.json','results/sat-palette-layout-lean.json'),
        namespace=NAMESPACE, generated=module, declarations=declarations,
    ) as (replay,metadata):
        def replay_groups(calls):
            for start in range(0,len(calls),6):
                group = ['  let finite := finiteSamples.toOption.getD []',
                         '  let binary := binarySamples.toOption.getD []',*calls[start:start+6]]
                yield from replay(prelude,group,len(group))

        stats = dict(exact=summarize(replay_groups(ordinary),profiles(routes,False)),
                     counted=summarize(replay_groups(raw),profiles(counted,True)))
    report = dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in routes},replay=stats,
                  counted_routes=[r['id'] for r in counted],counted_steps={r['id']:r['steps'] for r in counted},
                  memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/'results/sat-palette-count-routes-lean.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
