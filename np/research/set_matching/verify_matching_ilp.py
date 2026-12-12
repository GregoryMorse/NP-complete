"""Replay the matching-family ILP adapters and their registered consumers."""

from itertools import product
import json

from np.families.deletions import oracle_work
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction, registry
from np.research.circuits import verify_registered_sat_circuit as circuit
from np.research.color_tables import verify_palette_count_routes as palette, verify_registered_sat_palette as colors
from np.research.cuts import verify_registered_sat_cut as cut
from np.research.graph_deletion.check_tight_cover import target_census
from np.research.graph_deletion.verify_registered_routes import summarize
from np.research.hamiltonian_ports import verify_registered_sat_ports as cycle, verify_registered_sat_suffixes as suffix
from np.research.lean_checked_replay import checked_build
from np.research.quadratic import verify_registered_sat_qubo as qubo
from np.routing import build_route, route_registry

from . import registered_matching_ilp as recipes
from .verify_registered_routes import HERE, ROOT, code, data, fixtures, inventory, words, world_size


RECEIPT = 'results/matching-ilp-lean.json'
BRIDGES = tuple('NPFormal.' + field for field in (
    'SetRelationILP.normalized_member', 'SetRelationILP.normalized_nodup', 'SetRelationILP.compressed_support',
    'SetRelationILP.exact_semantics', 'SetRelationILP.exact_missing', 'SetRelationILP.exact',
    'SetRelationILP.packing_semantics', 'SetRelationILP.packing_obstruction', 'SetRelationILP.packing',
    'MatchingILP.sparseExact', 'MatchingILP.label_present', 'MatchingILP.x3c', 'MatchingILP.perfect',
    'MatchingILP.matching',
))
BOUNDS = tuple('NPFormal.SetRelationExtremes.' + field for field in (
    'actual_cube', 'full_cube', 'cube_minimum', 'exact_minimum', 'strict_minimum',
    'strict_attained', 'decision_attained', 'obstruction_minimum',
))
SIZES = tuple('NPFormal.SetRelationSizes.' + field for field in (
    'exact_sizes', 'packing_rows', 'packing_nonzeros', 'packing_coefficient_bits',
    'packing_rhs_bits', 'packing_payload',
))
DIRECT = ('research/set_matching/registered_matching_ilp.py','research/set_matching/verify_matching_ilp.py',
          'encodings/set_matching_sizes.py','transforms/set_matching.py','families/set_matching.py','formulas.py')


def direct_profile(entry, p):
    key = entry['id']
    built = build_reduction(key,p)
    target = built.target
    expected = evaluate_formula(formula_spec(entry),entry,p)
    assert expected == predict_parameters(entry,p) == target.parameters
    source_words = {w for w in product((False,True),repeat=len(p.sets)) if p.accepts(w)}
    target_words = {w for w in product((False,True),repeat=target.nvars) if target.accepts(w)}
    assert target_words == {built.encode(w) for w in source_words}
    assert source_words == {built.decode(w) for w in target_words}
    assert all(built.decode(built.encode(w)) == w for w in source_words)
    assert all(built.encode(built.decode(w)) == w for w in target_words)
    forward = [[code(p,w),code(target,built.encode(w)),code(p,w)] for w in source_words]
    capacity = world_size(target)
    complete = capacity <= 256
    reverse = [[code(target,w),code(p,built.decode(w)),code(target,w)] for w in target_words] if complete else []
    return dict(route=key,source=data(p),target=data(target),factors=[1],source_worlds=world_size(p),
                target_worlds=capacity if complete else 0,complete=complete,forward=sorted(forward),reverse=sorted(reverse))


def expected_route(row, p):
    kind = row['target']
    if kind.startswith(('normalized-graph-color','normalized-3-color')):
        return palette.inventory(row,p,False)
    adapter = {
        'circuit-sat': circuit.inventory,
        'max-cut': cut.inventory,
        'precoloring-extension-3': colors.inventory,
        'list-3-coloring': colors.inventory,
        'qubo-threshold': qubo.inventory,
    }.get(kind,inventory)
    return adapter(row['id'],build_route(row['id'],p),row['steps'])


def route_examples(row):
    cases = recipes.route_samples(row)
    return fixtures(row['source']) if cases is None else cases


def graph_profile(row, p, observed, stats):
    build = build_route(row['id'],p)
    target = build.target
    assert observed['route'] == row['id'] and observed['source'] == data(p)
    assert observed['bound'] == target.threshold and observed['factors'] == [1]*len(row['steps'])
    (orders,), undirected, directed = observed['shape']
    emitted = list(map(tuple,directed if target.arcs else undirected))
    assert orders[int(target.arcs)] == target.graph.nvertices and tuple(sorted(emitted)) == target.graph.edges
    index = {edge:i for i,edge in enumerate(emitted)}
    slots = [index[e] for e in target.graph.edges] if target.arcs else range(target.slots)
    models = words(p)
    lifted = {build.encode(w):w for w in models}
    assert len(lifted) == len(models)
    assert all(target.accepts(v) and build.decode(v) == w for v,w in lifted.items())
    observed_images = []
    for source,bitmap,back in observed['forward']:
        assert len(bitmap) == target.slots and all(type(bit) is bool for bit in bitmap)
        observed_images.append([source,tuple(bitmap[i] for i in slots),back])
    assert sorted(observed_images) == sorted([code(p,w),v,code(p,w)] for v,w in lifted.items())
    if oracle_work(target,40_000) <= 40_000:
        assert set(lifted) == target_census(target,independent=True)
        stats['completed_targets'] += 1
    stats['profiles'] += 1
    stats['forward_pairs'] += len(lifted)


def audit_profiles(routes, calls):
    ordinary,graphs,cycles,suffixes = [],[],[],[]
    for row,call in zip(routes,calls,strict=True):
        destination = row['target']
        if destination in recipes.TARGETS:
            graphs.append((row,call))
        elif destination in recipes.GRAPHS:
            cycles.append((row,call))
        elif destination in recipes.suffixes.DESTINATIONS:
            suffixes.append((row,call))
        else:
            ordinary.append((row,call))
    return ordinary,graphs,cycles,suffixes


def main():
    memory = limit_memory(1450)
    definitions, catalogue = registry(), route_registry()
    routes = recipes.selected(definitions,catalogue)
    module, (prelude,calls), names, ids = recipes.generate(definitions,catalogue)
    audited = [*BRIDGES,*BOUNDS,*SIZES,*(f'NPFormal.{recipes.NAMESPACE}.{name}{tail}' for name in names
                                  for tail in ('','_factor','_witnesses'))]
    entries = {row['id']:row for row in definitions['implementations']}
    known = recipes.primitives(definitions)
    local = ('hamiltonian_ports',*(p for p in suffix.LOCAL if p != 'set_matching'))
    with checked_build(
        ROOT, modules=(*recipes.IMPORTS,*recipes.PROBE_IMPORTS,'DeletionSatDecision'),
        local_roots=(HERE,*(ROOT/'research'/p for p in local)),
        inputs=(*DIRECT,'routing.py','routes.json','reductions.json'),
        receipts=(suffix.RECEIPT,'results/matching-registered-routes-lean.json',
                  'results/sat-cut-lean.json','results/sat-palette-count-routes-lean.json'),
        namespace=recipes.NAMESPACE, generated=module, declarations=audited,
    ) as (run, metadata):
        def replay(calls, batch=3):
            for start in range(0,len(calls),batch):
                group = ['  let finite := finiteSamples.toOption.getD []',
                         '  let binary := binarySamples.toOption.getD []', *calls[start:start+batch]]
                yield from run(prelude,group,len(group))

        ordinary, graphs, cycles, endings = audit_profiles(routes,calls)
        direct = (direct_profile(entries[key],p) for key,(domain,*_) in recipes.STEPS.items()
                  for p in recipes.direct_samples(domain))
        stats = dict(
            direct=summarize(replay(recipes.direct_calls(),1),direct),
            ordinary=summarize(replay([call for _,call in ordinary]),
                               (expected_route(r,p) for r,_ in ordinary for p in route_examples(r))),
            graph_exact=dict(profiles=0,completed_targets=0,forward_pairs=0),
            cycles=dict(profiles=0,complete_targets=0,lean_forward_pairs=0,python_forward_pairs=0),
            suffixes=dict(profiles=0,complete_profiles=0,complete_yes=0,complete_no=0,
                          lean_profiles=0,lean_pairs=0,python_pairs=0,tsp_size_only=0),
        )
        for choices, verifier, key in (
            (graphs,graph_profile,'graph_exact'),
            (cycles,lambda r,p,row,stats: cycle.verify_profile(r,p,row,stats),'cycles'),
            (endings,lambda r,p,row,stats: suffix.verify_profile(r,p,row,stats,known),'suffixes'),
        ):
            inputs = ((r,p) for r,_ in choices for p in route_examples(r))
            for observed,(row,p) in zip(replay([call for _,call in choices],1),inputs,strict=True):
                verifier(row,p,observed,stats[key])
    result = dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in routes},replay=stats,
                  memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
