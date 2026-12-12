"""Use the checked exact frontends with the registered raw counting suffixes."""

import re

from np.families.set_matching import ThreeMatching
from np.formal.generate_numeric_routes import validate_primitives
from np.research.clique_partitions import partition_cnf_routes as partition
from np.research.color_tables import palette_count_routes as palette, raw_coloring_routes as coloring
from np.research.long_walks import registered_walk_routes as walks
from np.research.maxsat import outgoing_routes as maxsat
from np.research.nae_reverse import positive_routes as positive, routes as nae
from np.research.native_hamiltonian_paths import path_verifier_routes as paths
from np.research.set_matching import registered_matching_ilp as matching_ilp, registered_routes as matching
from np.research.steiner import outgoing_routes as steiner
from np.research.tsp import registered_routes as tsp
from np.routing import approved_count_fallback


NAMESPACE = 'RankedCountedRoutes'
IMPORTS = (*coloring.IMPORTS[:-2],tsp.PROBE,steiner.PROBE,maxsat.PROBE,'PathVerifierProbes',
           'WalkDispatchProbes','PartitionBinaryCNF','PartitionProbes','MatchingProbes','NaeSizes','PositiveNaeWitnesses',
           'CountedRouteRoundtrips')
RAW_SUFFIXES = nae.RAW | palette.RAW
SOURCE_NODES = matching_ilp.NODES | {
    'tsp':'WeightedTours.problem', 'steiner-tree':'WeightedSteiner.problem',
    coloring.RAW:'RawColorWords.problem', coloring.THREE:'RawColorWords.three',
    coloring.PARTITION:'CliquePartitionWords.problem',
}
DESTINATION_NODES = palette.NODES | nae.NODES | {
    'graph-coloring':'PalettePermutations.rawProblem', '3-coloring':'PalettePermutations.rawProblem',
}


def frontends(data):
    return tsp.STEPS | steiner.STEPS | maxsat.STEPS | paths.STEPS | coloring.STEPS | partition.STEPS | walks.steps(data) | {
        f'SM09-{matching.THRESHOLD}': matching_ilp.STEPS[f'SM09-{matching.THRESHOLD}'],
    }


def selected(data, catalogue):
    starters = frontends(data)
    ranked = set(data['frontier']['implemented_problem_ids'])
    return [r for r in catalogue['routes']
            if r['counting']=='constant_factor' and r['steps'][0] in starters
            and {r['source'],r['target']}<=ranked and RAW_SUFFIXES.keys() & set(r['steps'])]


def fixtures(source):
    if source=='tsp':
        return tsp.fixtures()
    if source=='steiner-tree':
        return steiner.fixtures()
    if source in maxsat.VIEWS:
        return maxsat.fixtures(source,large_layout=True)
    if source in paths.VIEWS:
        return paths.fixtures(source,large_layout=True)
    if source in (coloring.RAW,coloring.THREE):
        return coloring.fixtures(source,large_layout=True)
    if source==coloring.PARTITION:
        return partition.fixtures()[:2]
    if source==matching.THRESHOLD:
        return [ThreeMatching((0,0,0),(),k) for k in (0,1)]
    if source in walks.VIEWS:
        cases = walks.fixtures(source)
        return [cases[0],cases[-1] if source=='longest-cycle' else cases[1]]
    raise KeyError(source)


def lean_view(source):
    cases = fixtures(source)
    if source=='tsp':
        name, render = 'TourCNFProbes.view', tsp.lean_instance
    elif source=='steiner-tree':
        name, render = 'SteinerCNFProbes.view', steiner.lean_instance
    elif source in maxsat.VIEWS:
        name, render = 'MaxSatOutgoingProbes.'+maxsat.VIEWS[source], maxsat.lean_instance
    elif source in paths.VIEWS:
        name, render = 'PathVerifierProbes.'+paths.VIEWS[source][0], lambda p: paths.lean_instance(p,source)
    elif source==coloring.RAW:
        name, render = 'RawColorProbes.rawView', coloring.lean_instance
    elif source==coloring.THREE:
        name, render = 'RawColorProbes.threeView', coloring.lean_graph
    elif source==coloring.PARTITION:
        return 'PartitionProbes.partitionView '+partition.lean_cases(cases)
    elif source==matching.THRESHOLD:
        name, render = 'MatchingProbes.thresholdView', matching.lean_instance
    elif source in walks.VIEWS:
        name, render = 'WalkDispatchProbes.'+walks.VIEWS[source], walks.lean_instance
    else:
        raise KeyError(source)
    return name+' ['+', '.join(render(p) for p in cases)+']'


def generate(data, catalogue):
    rows = selected(data,catalogue)
    primitives = coloring.primitives(data) | frontends(data) | positive.STEPS
    validate_primitives(data,{s:primitives[s] for row in rows for s in row['steps'] if s not in RAW_SUFFIXES})
    checked = {p['id']:p for p in data['implementations']}
    lines = [*('import ' + i for i in dict.fromkeys(IMPORTS)), 'set_option autoImplicit false',
             'set_option warningAsError true', f'namespace NPFormal.{NAMESPACE}',
             'open ReductionRoute TypedGraphRoutes NumericRoutes','']
    names, ids, calls = [], [], []
    sources = {}
    for row in rows:
        assert approved_count_fallback(row,data), row['id']
        identifier = row['id']
        name = 'r_'+re.sub(r'[^A-Za-z0-9]','_',identifier)
        source, target = SOURCE_NODES[row['source']], DESTINATION_NODES[row['target']]
        factor = row['count_factor']
        route = '.identity _'
        for step in reversed(row['steps']):
            if step in RAW_SUFFIXES:
                src,dst,fn,opts,term = RAW_SUFFIXES[step]
                p = checked[step]
                assert (p['source'],p['target'],p['function'],p['options'])==(src,dst,fn,opts)
                assert p['counting']=='constant_factor' and p['count_factor']==factor
            else:
                term = f'({primitives[step][4]}).toUniform'
            route = f'.cons {term} ({route})'
        lines.extend((
            f'def {name} : Route {source} {target} := {route}',
            f'theorem {name}_factor (p : ({source}).Instance) : (factorTrace {name} p).prod={factor} := rfl',
            f'def {name}_witnesses (p : ({source}).Instance) :',
            f'    WitnessEquiv (Solutions {target} (evaluate {name} p)) (Solutions {source} p × Fin {factor}) :=',
            f'  (witnessed {name} p).trans ((WitnessEquiv.refl _).product (WitnessEquiv.finCast ({name}_factor p)))','',
        ))
        names.append(name)
        ids.append(identifier)
        fixture = sources.setdefault(row['source'],'cases_'+row['source'].replace('-','_'))
        calls.append(f'  CountedRouteRoundtrips.replay "{identifier}" {name} {fixture}')
    lines.extend((f'end NPFormal.{NAMESPACE}',''))
    prelude = [f'import {NAMESPACE}',f'open NPFormal NPFormal.{NAMESPACE}',
               *(f'def {name} := {lean_view(src)}' for src,name in sources.items())]
    return '\n'.join(lines),('\n'.join(prelude),calls),names,ids
