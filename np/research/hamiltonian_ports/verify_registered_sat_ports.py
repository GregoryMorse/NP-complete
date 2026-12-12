"""Verify exact fallback routes ending at a guarded Hamiltonian cycle."""

import json

from np.graphs import cycles
from np.optimality.memory import limit_memory, peak_memory
from np.research.circuits import registered_circuit_cnf as circuit_cnf
from np.research.color_tables.verify_registered_sat_palette import color_packet
from np.research.lean_checked_replay import checked_build
from np.research.set_matching.verify_registered_routes import code, fixtures, words
from np.registry import build_reduction, registry
from np.routing import build_route, route_registry

from .registered_sat_ports import IMPORTS, NAMESPACE, PROBE_IMPORTS, WITNESS_VERTEX_CAP, generate, selected
from .verify import HERE, ROOT


RECEIPT = 'results/sat-hamiltonian-routes-lean.json'


def verify_profile(route, source, result, stats):
    built = build_route(route['id'],source)
    graph = built.target
    clause_input = source
    for step in route['steps'][:-1]:
        clause_input = build_reduction(step,clause_input).target
    assert result['route'] == route['id'] and result['source'] == color_packet(source)
    assert result['cnf'] == color_packet(clause_input)
    assert result['n'] == graph.nvertices and sorted(map(tuple,result['edges'])) == list(graph.edges)
    assert result['factors'] == [1]*len(route['steps'])
    models = words(source)
    images = {built.encode(w):w for w in models}
    assert len(images) == len(models)
    assert all(graph.accepts(cycle) and built.decode(cycle) == w for cycle,w in images.items())
    small = graph.nvertices <= WITNESS_VERTEX_CAP
    assert result['check_words'] == small
    if small:
        expected = sorted([code(source,w),list(cycle),code(source,w)] for cycle,w in images.items())
        assert sorted(result['witnesses']) == expected
        assert set(cycles(graph)) == set(images)
        stats['complete_targets'] += 1
        stats['lean_forward_pairs'] += len(images)
    else:
        assert not result['witnesses']
    stats['profiles'] += 1
    stats['python_forward_pairs'] += len(images)


def samples(route):
    source = route['source']
    return circuit_cnf.fixtures() if source == circuit_cnf.CIRCUIT else fixtures(source)


def main():
    memory = limit_memory(1450)
    definitions,catalogue = registry(),route_registry()
    routes = selected(definitions,catalogue)
    module,(prelude,calls),names,ids = generate(definitions,catalogue)
    declarations = [f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in names
                    for suffix in ('','_factor','_witnesses','_prefix')]
    local = ('hamiltonian_guarded_ports','quadratic','circuits','set_matching','graph_deletion','triples','maxsat',
             'steiner','cuts','color_tables','set_cover_ilp','dominating_set','exact_one_reverse','nae_reverse',
             'pseudo_boolean')
    with checked_build(
        ROOT,modules=(*IMPORTS,*PROBE_IMPORTS),local_roots=(HERE,*(ROOT/'research'/p for p in local)),
        inputs=('research/hamiltonian_ports/registered_sat_ports.py',
                'research/hamiltonian_ports/verify_registered_sat_ports.py','routing.py','routes.json'),
        receipts=('results/sat-ilp-routes-lean.json',),
        namespace=NAMESPACE,generated=module,declarations=declarations,
    ) as (replay,metadata):
        stats = dict(profiles=0,complete_targets=0,lean_forward_pairs=0,python_forward_pairs=0,
                     lean_witness_vertex_cap=WITNESS_VERTEX_CAP)
        for start in range(0,len(routes),4):
            batch = routes[start:start+4]
            group = ['  let finite := finiteSamples.toOption.getD []','  let binary := binarySamples.toOption.getD []',
                     *calls[start:start+4]]
            cases = ((route,p) for route in batch for p in samples(route))
            for result, (route,p) in zip(replay(prelude,group,len(group)),cases,strict=True):
                verify_profile(route,p,result,stats)
    report = dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in routes},replay=stats,
                  memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
