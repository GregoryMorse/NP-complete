"""Verify registered extensions of the numbered SAT-to-cycle routes."""

from np.formal.generate_numeric_routes import exact_declaration, validate_primitives
from np.research.set_matching import registered_routes as matching
from np.routing import approved_fallback

from . import registered_sat_ports as ports


NAMESPACE = 'RegisteredSatSuffixes'
IMPORTS = (*ports.IMPORTS, 'SatCycleSuffixSizes')
PROBE_IMPORTS = (*ports.PROBE_IMPORTS, 'SatCycleSuffixProbes')
DHC = 'directed-hamiltonian-cycle'
UHC = 'undirected-hamiltonian-cycle'
DHP = 'directed-hamiltonian-path'
UHP = 'undirected-hamiltonian-path'
ST = 'st-directed-hamiltonian-path'
LP = 'longest-path'
LC = 'longest-cycle'
TSP = 'tsp'
METRIC_REFERENCES = {'CREF-metric-sat-tsp', 'CREF-metric-3sat-tsp'}
SPLIT_REFERENCES = {'CREF-sat-dhc-uhc', 'CREF-sat-3sat-dhc-uhc'}

SUFFIXES = {
    'H02': (DHC, UHC, 'directed_to_undirected', {}, 'SatCycleSuffixes.split'),
    'K25-dhc-dhp': (DHC, DHP, 'cycle_to_directed_path', {}, 'SatCycleSuffixes.directedPath'),
    'K25-dhc-uhp': (DHC, UHP, 'directed_cycle_to_undirected_path', {}, 'SatCycleSuffixes.undirectedPath'),
    'K25-dhc-st': (DHC, ST, 'cycle_to_st_path', {}, 'SatCycleSuffixes.fixedPath'),
    'LW01-longest-path': (UHP, LP, 'hamiltonian_to_longest_walk', {'cyclic': False},
                          'SatCycleSuffixes.longestPath'),
    'LW01-longest-cycle': (UHC, LC, 'hamiltonian_to_longest_walk', {'cyclic': True},
                           'SatCycleSuffixes.longestCycle'),
    'H05Z': (UHC, TSP, 'hamiltonian_to_tsp', {'zero_one': True}, 'HamiltonianCosts.reduction true'),
    'H05': (UHC, TSP, 'hamiltonian_to_tsp', {'zero_one': False}, 'HamiltonianCosts.reduction false'),
}
DESTINATIONS = {
    UHC: ('(cycleProblem false)', 'split', ('H02',)),
    DHP: ('PathCycleSemantics.problem', 'directedPath', ('K25-dhc-dhp',)),
    UHP: ('SatCycleSuffixes.undirectedPathProblem', 'undirectedPath', ('K25-dhc-uhp',)),
    ST: ('FixedCyclePaths.problem', 'fixedPath', ('K25-dhc-st',)),
    LP: ('RegisteredLongestPath.problem', 'longestPath', ('K25-dhc-uhp', 'LW01-longest-path')),
    LC: ('SpanningLongestCycle.problem', 'longestCycle', ('LW01-longest-cycle',)),
    TSP: ('WeightedTours.problem', 'tsp', ('H05Z',)),
}
NODES = ports.prior.NODES | {kind: node for kind,(node,_,_) in DESTINATIONS.items()}


def pivot(row, known):
    target = row['target']
    _,_,tail = DESTINATIONS[target]
    tails = (tail, ('H05',)) if target == TSP else (tail,)
    for ending in tails:
        if tuple(row['steps'][-len(ending):]) == ending:
            prefix = row['steps'][:-len(ending)]
            expected = 'H06' if target in (LC,TSP) else 'H03'
            if prefix and prefix[-1] in (f'{expected}-sat', f'{expected}-3sat') and all(
                step in known and step not in ports.STEPS for step in prefix[:-1]
            ):
                return prefix
    return None


def selected(data, catalogue):
    known = ports.primitives(data)
    return [r for r in catalogue['routes'] if r['counting'] == 'bijective' and
            r['target'] in DESTINATIONS and pivot(r,known) is not None]


def generate(data, catalogue):
    known = ports.primitives(data) | SUFFIXES
    validate_primitives(data,known)
    lines = [*('import ' + i for i in IMPORTS), 'set_option autoImplicit false',
             'set_option warningAsError true', f'namespace NPFormal.{NAMESPACE}',
             'open ReductionRoute TypedGraphRoutes NumericRoutes', '']
    names, ids, calls = [], [], []
    for row in selected(data,catalogue):
        if row['id'] in METRIC_REFERENCES:
            assert row['admission'] == 'reference' and row['output_scenario'] == 'positive_metric'
        elif row['id'] in SPLIT_REFERENCES:
            assert row['admission'] == 'reference' and row['review_basis'] == 'direct_exists_reference_only'
        else:
            assert approved_fallback(row,data)
        prefix = pivot(row,known)
        at_ports = prefix[-1]
        cnf = known[at_ports][0]
        directed = at_ports.startswith('H03')
        terms = known
        if not directed:
            term = 'SatCycleSuffixes.symmetricSat' if cnf == 'sat' else 'SatCycleSuffixes.symmetricThree'
            terms = known | {at_ports: (*known[at_ports][:4],term)}
        name, body = exact_declaration(row,NODES,terms)
        lines.extend(body)
        names.append(name)
        ids.append(row['id'])
        clausal = '.identity _'
        for step in reversed(prefix[:-1]):
            clausal = f'.cons ({known[step][4]}).toUniform ({clausal})'
        lines.extend((f'def {name}_prefix : Route {NODES[row["source"]]} {NODES[cnf]} :=',
                      f'  {clausal}', ''))
        as_cnf = 'id' if cnf == 'sat' else 'Subtype.val'
        view = 'SatCycleSuffixProbes.' + DESTINATIONS[row['target']][1]
        calls.append(f'  SatCycleSuffixProbes.probes "{row["id"]}" {str(directed).lower()} {name} {name}_factor '
                     f'{name}_prefix {as_cnf} {ports.prior.view(row["source"],True)} {view}')
    lines.extend((f'end NPFormal.{NAMESPACE}',''))
    prelude = [f'import {NAMESPACE}', *('import ' + i for i in PROBE_IMPORTS),
               'open NPFormal NPFormal.CSPRouteProbes', f'open NPFormal.{NAMESPACE}', matching.fixture_definitions()]
    return '\n'.join(lines), ('\n'.join(prelude), calls), names, ids
