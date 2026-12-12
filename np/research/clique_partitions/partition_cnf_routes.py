"""Registry-matched compositions through the binary clique partition frontend."""

from itertools import combinations

from np.families.partitions import CliquePartition
from np.formal.generate_numeric_routes import exact_declaration, validate_primitives
from np.graphs import Graph
from np.research.set_matching import registered_matching_ilp as prior
from np.routing import approved_fallback

from . import registered_routes as incoming


NAMESPACE = 'RegisteredPartitionCNF'
IMPORTS = (*prior.IMPORTS, 'PartitionBinaryMinima')
PROBE_IMPORTS = ('PartitionBinaryProbes',)
STEPS = {
    f'CP04-{target}-binary': (incoming.PARTITION,target,'clique_partition_to_cnf',
        {'width_three':narrow,'domain_encoding':'binary'},f'PartitionBinaryCNF.{proof}')
    for target,narrow,proof in (('sat',False,'sat'),('3sat',True,'three'))
}


def primitives(data):
    return prior.primitives(data) | incoming.STEPS | STEPS


def selected(data, catalogue):
    known = primitives(data)
    return [r for r in catalogue['routes'] if r['counting'] == 'bijective' and
            r['steps'][0] in STEPS and set(r['steps']) <= known.keys()]


def declaration_primitives(row, known):
    target = row['target']
    if target in prior.suffixes.DESTINATIONS:
        split = prior.suffixes.pivot(row,known)
        if split and split[-1].startswith('H06'):
            key = split[-1]
            return known | {key: (*known[key][:4],'SatCycleSuffixes.symmetricThree')}
    return known


def fixtures(direct=False):
    data = [(0,(),-1),(0,(),0),(2,(),1),(2,((0,1),),2),(3,((0,1),(1,2)),2)]
    if direct:
        path = ((0,1),(1,2))
        data.extend([
            (0,(),2**128),(1,(),-2**128),(1,(),1),(2,((0,1),),0),(2,(),2),
            (2,((0,1),),1),(3,path,1),(3,path,2**128),(4,((0,1),),2),
            (5,tuple(combinations(range(5),2)),2),
            (4,((0,2),(1,3)),3),(5,((0,1),(1,2),(2,3),(3,4)),3),
            (5,tuple(combinations(range(5),2)),5),
            (6,tuple(e for e in combinations(range(6),2) if sum(e)%3),5),
        ])
    return [CliquePartition(Graph(n,edges,False),k) for n,edges,k in data]


def live_fixture(row):
    """Keep the live circuit case below the dense Hamiltonian layout scale."""
    return not any(step.startswith(('H03-','H06-')) for step in row['steps'][1:])


def route_fixtures(row):
    cases = fixtures()
    return cases if live_fixture(row) else cases[:-1]


def lean_cases(instances):
    items = []
    for p in instances:
        n = p.graph.nvertices
        es = '[' + ','.join(f'({a},{b})' for a,b in p.graph.edges) + ']'
        g = f'SatCliquePartitions.listed (PartitionProbes.listedInput {n} {es} (by decide) (by decide))'
        items.append(f'⟨{g},({p.threshold})⟩')
    return '['+', '.join(items)+']'


def generate(data, catalogue):
    known = primitives(data)
    validate_primitives(data,known)
    lines = [*('import ' + i for i in dict.fromkeys(IMPORTS)), 'set_option autoImplicit false',
             'set_option warningAsError true', f'namespace NPFormal.{NAMESPACE}',
             'open ReductionRoute TypedGraphRoutes NumericRoutes', '']
    nodes = prior.NODES | {incoming.PARTITION:'CliquePartitionWords.problem'}
    names, ids, calls = [], [], []
    for row in selected(data,catalogue):
        assert approved_fallback(row,data), row['id']
        name, body = exact_declaration(row,nodes,declaration_primitives(row,known))
        lines.extend(body)
        names.append(name)
        ids.append(row['id'])
        inputs = 'routeInputs' if live_fixture(row) else 'hamiltonianInputs'
        calls.append(f'  PartitionBinaryProbes.route "{row["id"]}" {name} {name}_factor {inputs}')
    lines.extend((f'end NPFormal.{NAMESPACE}', ''))
    prelude = [f'import {NAMESPACE}', 'import PartitionBinaryProbes',
               f'open NPFormal NPFormal.{NAMESPACE}',
               f'def routeInputs : List CliquePartitionWords.Instance := {lean_cases(fixtures())}',
               f'def hamiltonianInputs : List CliquePartitionWords.Instance := {lean_cases(fixtures()[:-1])}',
               f'def directInputs : List CliquePartitionWords.Instance := {lean_cases(fixtures(True))}']
    return '\n'.join(lines), ('\n'.join(prelude), calls), names, ids
