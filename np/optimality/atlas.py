"""Truthful optimality scope for every selected ordered pair and primitive."""
from collections import Counter, defaultdict
import json
from pathlib import Path
from np.registry import registry
from np.routing import route_registry


def raw_resolution(data,selected,gaps):
    """Keep mathematical exclusions and conditional exceptions out of the route count."""
    from np.routing import route_coverage
    raw = route_coverage(len(selected), data=data, problem_ids=selected)
    remaining = {(c['source'],c['target']) for c in raw['cells'] if c['status']=='missing'}
    if not gaps.keys() <= remaining:
        raise ValueError('A negative classification now has an implementation')
    implemented = raw['covered_cells']
    excluded = sum(status=='impossible' for status in gaps.values())
    return dict(implemented=implemented, proved_impossible=excluded,
                closed=implemented+excluded, deferred=len(gaps)-excluded,
                unclassified=len(remaining)-len(gaps))


def registry_proofs(routes, selected, exact, uniform):
    """Count registered programs once, including sources outside the raw grid."""
    contract = {r['id']: r['counting'] for r in routes}
    if len(contract) != len(routes):
        raise ValueError('duplicate route IDs')
    if exact & uniform or any(contract.get(i) != 'bijective' for i in exact) or any(
            contract.get(i) != 'constant_factor' for i in uniform):
        raise ValueError('Lean route evidence disagrees with the registry')
    grid = set(selected)
    result = {}
    for kind, checked in [('bijective', exact), ('constant_factor', uniform)]:
        rows = [r for r in routes if r['counting'] == kind]
        on_grid = {r['id'] for r in rows if {r['source'], r['target']} <= grid}
        result[kind] = dict(registered=len(rows), checked=len(checked),
                            checked_inside_raw_grid=len(checked & on_grid),
                            checked_outside_raw_grid=len(checked - on_grid),
                            missing=[r['id'] for r in rows if r['id'] not in checked])
    if set(contract.values()) - result.keys():
        raise ValueError('unclassified route contract')
    return result


def manifest():
    data = registry()
    selected = data['frontier']['implemented_problem_ids']
    if len(selected) != len(set(selected)):
        raise ValueError('duplicate selected problem IDs')
    from .proof_reuse import formal_components, family_exact_routes
    formal = formal_components(data)
    proofs_by_primitive = defaultdict(list)
    for component in formal['components']:
        if component['evidence'] == 'kernel_checked_component':
            for identifier in component.get('primitive_consumers', []):
                proofs_by_primitive[identifier].append(component['id'])
    primitives = []
    for entry in data['implementations']:
        components = []
        if entry['function'] == 'cnf_to_3cnf':
            parsimonious = entry.get('options', {}).get('parsimonious', True)
            components = ['or4_exact.json' if parsimonious else 'or4_decision.json']
        if entry['function'] in ('sat_to_exact_one','cnf_to_directed_cycle','cnf_to_undirected_cycle'):
            components += ['boolean/or/exact-one/h3/exact.json']
        if entry['function']=='sat_to_nae':
            normalized=entry.get('options',{}).get('normalized',True)
            components += ['boolean/or/nae/h1/anchored-exact.json' if normalized
                           else 'boolean/or/nae/h1/raw-uniform-2.json']
            terminal = 'anchored-exact' if normalized else 'raw-uniform-two'
            components += [f'nae_terminal/{terminal}.json']
        if entry['function']=='circuit_to_cnf':
            components += ['and_gate.json','or_gate.json','xor_gate.json']
        primitives.append(dict(id=entry['id'], source=entry['source'], target=entry['target'],
                               counting=entry['counting'], global_optimality='not_proven',
                               local_component_certificates=components,
                               lean_scoped_components=proofs_by_primitive.get(entry['id'], []),
                               component_scope='Local Boolean interface kernels only; neither whole reduction nor Hamiltonian graph size is certified by these components. Shared NAE reference phase contributes one global factor, not one per gate.' if components else None))
    routes_by_cell = defaultdict(list)
    uniform_by_cell = defaultdict(list)
    conditional_by_cell = defaultdict(list)
    scopes_by_cell = defaultdict(list)
    gaps = {}
    widths_by_cell = defaultdict(list)
    exact_ids = family_exact_routes(formal)
    exact_ids.update(
        route for component in formal['components'] if component['evidence'] == 'kernel_checked_component'
        for route in component.get('exact_route_consumers', [])
    )
    uniform_ids = {route for component in formal['components'] if component['evidence'] == 'kernel_checked_component'
                   for route in component.get('uniform_count_route_consumers', [])}
    registered = route_registry()['routes']
    summary = registry_proofs(registered, selected, exact_ids, uniform_ids)
    for route in registered:
        if route['id'] in exact_ids:
            routes_by_cell[route['source'], route['target']].append(route['id'])
        if route['id'] in uniform_ids:
            uniform_by_cell[route['source'], route['target']].append(route['id'])
    for component in formal['components']:
        if component['evidence'] == 'kernel_checked_component':
            for route in component.get('conditional_count_routes', []):
                conditional_by_cell[route['source'], route['target']].append(route['id'])
            for scope in component.get('scoped_route_cells', []):
                scopes_by_cell[scope['source'], scope['target']].append(component['id'])
            for gap in component.get('raw_gaps', []):
                gaps[gap['source'],gap['target']] = gap['status']
            for plan in component.get('witness_width_plans', []):
                widths_by_cell[plan['source'], plan['target']].append(dict(
                    contract=component['applicable_contracts'][0], steps=plan['steps'],
                    worst_case_bits='n+1' if plan['extra_bits'] else 'n',
                    theorem=plan['declaration']))
    cells = [dict(source=source, target=target,
                  decision_global_optimality='not_proven',
                  exact_global_optimality='not_proven',
                  uniform_division_global_optimality='not_proven')
             for source in selected for target in selected]
    for cell in cells:
        cell_key = cell['source'], cell['target']
        verified_routes = routes_by_cell.get(cell_key)
        if verified_routes:
            cell['lean_verified_exact_routes'] = verified_routes
        uniform_routes = uniform_by_cell.get(cell_key)
        if uniform_routes:
            cell['lean_verified_uniform_count_routes'] = uniform_routes
        guarded_routes = conditional_by_cell.get(cell_key)
        if guarded_routes:
            cell['lean_verified_conditional_count_routes'] = guarded_routes
        if cell_key in scopes_by_cell:
            cell['lean_scoped_route_components'] = scopes_by_cell[cell_key]
        if cell_key in gaps:
            cell['raw_exact_gap'] = gaps[cell_key]
        if cell_key in widths_by_cell:
            cell['unrestricted_witness_width'] = widths_by_cell[cell_key]
    program_path=Path(__file__).resolve().parents[1]/'results/optimality/boolean/index.json'
    program=json.loads(program_path.read_text(encoding='utf-8')) if program_path.exists() else None
    return dict(schema_version=1, shared_formal_components=formal, selected_problems=selected, problem_count=len(selected),
                ordered_cells=len(cells), registered_route_semantics=summary,
                classified_raw_gaps=dict(Counter(gaps.values())),
                raw_exact_resolution=raw_resolution(data,selected,gaps),
                finite_portfolio_cells=sum('exact-route-portfolio' in v for v in scopes_by_cell.values()),
                globally_proven_cells=sum(all(cell[key] == 'proven' for key in (
                    'decision_global_optimality', 'exact_global_optimality',
                    'uniform_division_global_optimality')) for cell in cells),
                witness_width_optimality_cells=sum('unrestricted_witness_width' in cell for cell in cells),
                scoped_route_optimality_cells=sum('lean_scoped_route_components' in cell for cell in cells),
                interpretation='Unproved is not a claim of suboptimality or existence under each raw count contract. Normalized variants remain separately named.',
                cells=cells, primitives=primitives,
                proof_directory='results/optimality',
                local_boolean_program=(dict(profiles=len(program['profiles']),
                    status_counts=program['status_counts'],reused_proofs=program['reused_proofs'],
                    index='results/optimality/boolean/index.json') if program else None),
                expansion_priority='Audit templates, exact lower bounds and composition arguments before further square expansion.')


def write_manifest():
    import json
    path = Path(__file__).resolve().parents[1] / 'optimality_atlas.json'
    path.write_text(json.dumps(manifest(), indent=2) + '\n', encoding='utf-8')
    return path
