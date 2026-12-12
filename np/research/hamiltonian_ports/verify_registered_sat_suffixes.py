"""Audit typed cycle suffix routes and replay their registered constructors."""

import json

from np.families.walks import models as walks
from np.graphs import cycles
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction, registry
from np.research.lean_checked_replay import checked_build
from np.rubin import paths
from np.routing import build_route, route_registry
from np.tsp import tours

from .registered_sat_suffixes import IMPORTS, LC, LP, NAMESPACE, PROBE_IMPORTS, ST, TSP, UHC, generate, pivot, selected
from . import registered_sat_ports as ports
from .verify_registered_sat_ports import HERE, ROOT, code, color_packet, samples, words


RECEIPT = 'results/sat-hamiltonian-suffixes-lean.json'
INVENTORY_CAP = 24
WITNESS_CAP = 40
TSP_CAP = 96
LOCAL = ('hamiltonian_guarded_ports', 'quadratic', 'circuits', 'set_matching', 'graph_deletion',
         'triples', 'maxsat', 'steiner', 'cuts', 'color_tables', 'set_cover_ilp', 'dominating_set',
         'exact_one_reverse', 'nae_reverse', 'pseudo_boolean', 'hamiltonian_cycle_paths',
         'hamiltonian_cycle_destinations', 'native_hamiltonian_paths', 'fixed_path_cycle')
ADAPTERS = ('directedView', 'split', 'symmetric_graph', 'symmetricSat', 'symmetricThree',
            'directedPath', 'fixedPath', 'undirectedPath', 'longestPath', 'longestCycle')
COMPARISON = ('direct_live_or_false','empty_true_sizes','direct_dominates_split')
SIZES = ('exact_source', 'exact_undirected_sizes', 'path_sizes', 'fixed_positions', 'undirected_path_sizes',
         'longest_path_sizes', 'split_sizes', 'longest_cycle_sizes', 'zero_one_sizes', 'metric_sizes')


def graph_profile(target, packet):
    graph = getattr(target, 'graph', target)
    assert (packet['n'], packet['directed']) == (graph.nvertices, graph.directed)
    assert sorted(map(tuple, packet['edges'])) == list(graph.edges)
    if graph.nvertices <= INVENTORY_CAP:
        assert sorted(map(tuple, packet['actual'])) == list(graph.edges)
    else:
        assert packet['actual'] is None
    for field in ('threshold', 'start', 'end'):
        if field in packet:
            assert packet[field] == getattr(target,field)


def tsp_parameters(packet, n, zero_one):
    pairs = n*(n-1)//2
    budget = 0 if zero_one else n
    weight_bits = 1 if zero_one else 2
    budget_bits = max(1,budget.bit_length())
    assert (packet['n'],packet['bits'],packet['budget'],packet['budget_bits'],packet['pairs'],packet['payload']) == (
        n,weight_bits,budget,budget_bits,pairs,pairs*weight_bits+budget_bits)


def tsp_profile(target, packet, cycle):
    assert target.nvertices == cycle.nvertices
    p = target.parameters
    assert (packet['bits'],packet['budget'],packet['budget_bits'],packet['pairs'],packet['payload']) == tuple(
        p[k] for k in ('b_w','B','b_B','m_e','integer_payload_bits'))
    assert sorted(map(tuple,packet['support_edges'])) == list(cycle.edges)
    base = int(target.budget != 0)
    support = {(u,v) for u, row in enumerate(target.weights) for v in range(u+1,target.nvertices)
               if row[v] == base}
    assert support == set(cycle.edges)
    if target.nvertices <= INVENTORY_CAP:
        assert tuple(map(tuple,packet['weights'])) == target.weights
    else:
        assert packet['weights'] is None


def native_words(kind, target):
    if kind == TSP:
        return tours(target)
    if kind == UHC:
        return cycles(target)
    if kind in (LC,LP):
        return walks(target)
    if kind == ST:
        return (w for w in paths(target) if target.accepts(w))
    return paths(target)


def verify_profile(route, source, result, stats, known):
    prefix = pivot(route,known)
    clause_input = source
    for step in prefix[:-1]:
        clause_input = build_reduction(step,clause_input).target
    cycle = build_reduction(prefix[-1],clause_input).target
    assert result['route'] == route['id'] and result['source'] == color_packet(source)
    assert result['cnf'] == color_packet(clause_input)
    assert result['cycle_order'] == cycle.nvertices
    assert result['factors'] == [1]*len(route['steps'])
    kind, packet = route['target'], result['target']
    if kind == TSP:
        n = cycle.nvertices
        tsp_parameters(packet,n,route['steps'][-1] == 'H05Z')
        if n > TSP_CAP:
            assert result['target_order'] == n
            assert not packet['support_edges'] and packet['weights'] is None and not result['witnesses']
            stats['tsp_size_only'] += 1
            stats['profiles'] += 1
            return
    built = build_route(route['id'],source)
    target = built.target
    if kind == TSP:
        tsp_profile(target,packet,cycle)
    else:
        graph_profile(target,packet)
    n = packet['n']
    assert result['target_order'] == n
    models = words(source)
    images = {built.encode(w):w for w in models}
    assert len(images) == len(models)
    assert all(target.accepts(w) and built.decode(w) == source_word for w,source_word in images.items())
    if n <= WITNESS_CAP:
        expected = sorted([code(source,source_word),list(w),code(source,source_word)]
                          for w,source_word in images.items())
        assert sorted(result['witnesses']) == expected
        stats['lean_pairs'] += len(expected)
        stats['lean_profiles'] += 1
    else:
        assert not result['witnesses']
    if n <= INVENTORY_CAP:
        assert set(native_words(kind,target)) == set(images)
        stats['complete_profiles'] += 1
        stats['complete_yes' if images else 'complete_no'] += 1
    stats['python_pairs'] += len(images)
    stats['profiles'] += 1


def main():
    memory = limit_memory(1450)
    definitions, catalogue = registry(), route_registry()
    routes = selected(definitions,catalogue)
    assert routes
    module, (prelude,calls), names, ids = generate(definitions,catalogue)
    declarations = [f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in names
                    for suffix in ('','_factor','_witnesses','_prefix')]
    declarations.extend(f'NPFormal.SatCycleSuffixes.{a}' for a in (*ADAPTERS,*COMPARISON))
    declarations.extend(f'NPFormal.SatCycleSuffixSizes.{a}' for a in SIZES)
    with checked_build(
        ROOT, modules=(*IMPORTS,*PROBE_IMPORTS), local_roots=(HERE,*(ROOT/'research'/p for p in LOCAL)),
        inputs=('research/hamiltonian_ports/registered_sat_suffixes.py',
                'research/hamiltonian_ports/verify_registered_sat_suffixes.py','routes.json','routing.py','reductions.json'),
        receipts=('results/sat-hamiltonian-routes-lean.json',), namespace=NAMESPACE,
        generated=module, declarations=declarations,
    ) as (replay, metadata):
        stats = dict(profiles=0,complete_profiles=0,complete_yes=0,complete_no=0,
                     lean_profiles=0,lean_pairs=0,python_pairs=0,tsp_size_only=0,
                     inventory_cap=INVENTORY_CAP,witness_cap=WITNESS_CAP,tsp_cap=TSP_CAP)
        known = ports.primitives(definitions)
        for start in range(0,len(routes),4):
            batch = routes[start:start+4]
            group = ['  let finite := finiteSamples.toOption.getD []','  let binary := binarySamples.toOption.getD []',
                     *calls[start:start+4]]
            cases = ((route,p) for route in batch for p in samples(route))
            for result, (route,p) in zip(replay(prelude,group,len(group)),cases,strict=True):
                verify_profile(route,p,result,stats,known)
        assert all(stats[field] > 0 for field in ('complete_yes','complete_no','lean_pairs','tsp_size_only'))
    report = dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in routes},replay=stats,
                  memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
