"""Registry-matched typed compositions through the Steiner edge-set encoders."""

from itertools import combinations

from np.families.steiner import SteinerTree
from np.formal.generate_numeric_routes import exact_declaration, validate_primitives
from np.graphs import Graph
from np.research.clique_partitions.partition_cnf_routes import declaration_primitives
from np.research.color_tables import raw_coloring_routes as base
from np.research.set_matching import registered_matching_ilp as prior
from np.routing import approved_fallback


NAMESPACE = 'RegisteredSteinerOutgoing'
PROBE = 'SteinerCNFProbes'
IMPORTS = (*base.IMPORTS[:-2], PROBE)
SOURCE = 'steiner-tree'
NODES = prior.NODES | {base.PARTITION: 'CliquePartitionWords.problem', SOURCE: 'WeightedSteiner.problem'}
STEPS = {
    f'K25-verifier-steiner-tree-{target}': (
        SOURCE,target,'domain_to_cnf',{'source_id':SOURCE,'width_three':target=='3sat'},f'SteinerCNF.{lean}',
    )
    for target,lean in (('sat','sat'),('3sat','three'))
}


def selected(data, catalogue):
    known = base.primitives(data) | STEPS
    result = [r for r in catalogue['routes'] if r['counting']=='bijective' and r['steps'][0] in STEPS]
    assert all(set(r['steps']) <= known.keys() for r in result)
    return result


def instance(n, edges=(), terminals=(), weights=(), budget=0, bits=None):
    if bits is None:
        bits = max(1,max(weights,default=0).bit_length())
    return SteinerTree(Graph(n,edges,False),weights,terminals,budget,bits,max(1,budget.bit_length()))


def fixtures():
    return [instance(2,terminals=(0,1)),instance(1,terminals=(0,))]


def lean_instance(p):
    n = p.graph.nvertices
    tape = sum(1 << i for i,e in enumerate(combinations(range(n),2)) if e in p.graph.edges)
    terminals = sum(1 << v for v in p.terminals)
    seed = sum(a << (p.weight_bits*i) for i,a in enumerate(p.weights))
    return f'({PROBE}.input {n} {tape} {terminals} {p.weight_bits} {seed} {p.budget} (by decide))'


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
    values = ','.join(map(lean_instance,fixtures()))
    prelude = [f'import {NAMESPACE}',f'open NPFormal NPFormal.{NAMESPACE}',f'def fixtures := {PROBE}.view [{values}]']
    return '\n'.join(lines),('\n'.join(prelude),calls),names,ids
