"""Registry-matched typed compositions through the two T01 encoders."""

from itertools import combinations

from np.formal.generate_numeric_routes import exact_declaration, validate_primitives
from np.research.clique_partitions.partition_cnf_routes import declaration_primitives
from np.research.color_tables import raw_coloring_routes as base
from np.research.set_matching import registered_matching_ilp as prior
from np.routing import approved_fallback
from np.tsp import TSP


NAMESPACE = 'RegisteredTourCNF'
PROBE = 'TourCNFProbes'
IMPORTS = (*base.IMPORTS[:-2], PROBE)
NODES = prior.NODES | {base.PARTITION: 'CliquePartitionWords.problem', 'tsp': 'WeightedTours.problem'}
STEPS = {
    'T01-sat': ('tsp','sat','tsp_to_cnf',{'width_three':False,'degree_encoding':'auto'},'TourCNF.sat'),
    'T01-3sat': ('tsp','3sat','tsp_to_cnf',{'width_three':True,'degree_encoding':'auto'},'TourCNF.three'),
}


def selected(data, catalogue):
    known = base.primitives(data) | STEPS
    result = [r for r in catalogue['routes'] if r['counting']=='bijective' and r['steps'][0] in STEPS]
    assert all(set(r['steps']) <= known.keys() for r in result)
    return result


def instance(n, bits, weights, budget):
    matrix = [[0]*n for _ in range(n)]
    for (u,v),weight in zip(combinations(range(n),2),weights,strict=True):
        matrix[u][v] = matrix[v][u] = weight
    return TSP(matrix,budget,bits,max(1,budget.bit_length()))


def fixtures():
    return [instance(2,1,(0,),0), instance(3,1,(1,0,1),3)]


def lean_instance(g):
    b = g.bit_width
    seed = sum(g.weights[u][v] << (b*i) for i,(u,v) in enumerate(combinations(range(g.nvertices),2)))
    return f'(SortedTourProbes.weights {g.nvertices} {b} {seed} {g.budget} (by decide))'


def generate(data, catalogue):
    known = base.primitives(data) | STEPS
    validate_primitives(data,known)
    lines = [*('import ' + i for i in dict.fromkeys(IMPORTS)), 'set_option autoImplicit false',
             'set_option warningAsError true', f'namespace NPFormal.{NAMESPACE}',
             'open ReductionRoute TypedGraphRoutes NumericRoutes','']
    names, ids, calls = [], [], []
    for row in selected(data,catalogue):
        assert approved_fallback(row,data), row['id']
        name, body = exact_declaration(row,NODES,declaration_primitives(row,known))
        lines.extend(body)
        names.append(name)
        ids.append(row['id'])
        calls.append(f'  RawColorProbes.route "{row["id"]}" {name} {name}_factor fixtures')
    lines.extend((f'end NPFormal.{NAMESPACE}',''))
    prelude = [f'import {NAMESPACE}',f'open NPFormal NPFormal.{NAMESPACE}']
    values = ','.join(map(lean_instance,fixtures()))
    prelude.append(f'def fixtures := TourCNFProbes.view [{values}]')
    return '\n'.join(lines),('\n'.join(prelude),calls),names,ids
