"""Registry-matched routes through the raw labeled coloring frontends."""

from itertools import combinations

from np.families.coloring import Coloring
from np.formal.generate_numeric_routes import exact_declaration, validate_primitives
from np.graphs import Graph
from np.research.clique_partitions import partition_cnf_routes as previous
from np.research.set_matching import registered_matching_ilp as prior
from np.routing import approved_fallback


NAMESPACE = 'RegisteredRawColoring'
IMPORTS = (*prior.IMPORTS, 'SatCliquePartitions', 'RawColorSizes', 'RawColorRank')
PROBE_IMPORTS = ('RawColorProbes',)
RAW, THREE = 'graph-coloring', '3-coloring'
PARTITION = previous.incoming.PARTITION
STEPS = {
    f'K25-verifier-{source}-{target}': (
        source,target,'domain_to_cnf',{'source_id':source,'width_three':target=='3sat'},
        f'RawColorWords.includeThree.trans RawColorCNF.{lean}' if source==THREE else f'RawColorCNF.{lean}',
    )
    for source in (RAW,THREE) for target,lean in (('sat','sat'),('3sat','threeSat'))
}


def primitives(data):
    return prior.primitives(data) | previous.incoming.STEPS | STEPS


def selected(data, catalogue):
    known = primitives(data)
    return [r for r in catalogue['routes'] if r['counting']=='bijective' and
            r['steps'][0] in STEPS and set(r['steps'])<=known.keys()]


def make(n, edges, k, source=RAW):
    return Coloring(Graph(n,edges,False),k,kind=source)


def complete(n):
    return tuple(combinations(range(n),2))


def fixtures(source, direct=False, large_layout=False):
    triangle = complete(3)
    cases = [(0,(),3),(4,complete(4),3)]
    if not large_layout:
        cases.append((2,((0,1),),3))
    if direct:
        cases.extend([(1,(),3),(3,triangle,3),(3,((0,1),(1,2)),3),(5,(),3)])
        if source==RAW:
            cases.extend([(0,(),0),(1,(),0),(1,(),1),(2,(),1),(2,((0,1),),1),
                          (2,((0,1),),2),(3,triangle,2),(4,(),4),(2,((0,1),),9),
                          (2,((0,1),),17),(2,((0,1),),2**28+3)])
    return [make(n,edges,k,source) for n,edges,k in cases]


def large_layout(row):
    return any(s.startswith(('H03-','H06-')) for s in row['steps'][1:])


def reference_fixtures():
    return [make(n,(),k) for n,k in [(0,3),(3,1),(4,2),(5,3),(3,4),(2,5)]]


def lean_graph(p):
    es = '[' + ','.join(f'({a},{b})' for a,b in p.graph.edges) + ']'
    return f'SatCliquePartitions.listed (PartitionProbes.listedInput {p.graph.nvertices} {es} (by decide) (by decide))'


def lean_instance(p):
    return f'⟨{lean_graph(p)},{p.colors}⟩'


def qualifier(source):
    return 'labeledThree' if source==THREE else 'labeledRaw'


def generate(data, catalogue):
    known = primitives(data)
    validate_primitives(data,known)
    lines = [*('import ' + i for i in dict.fromkeys(IMPORTS)), 'set_option autoImplicit false',
             'set_option warningAsError true', f'namespace NPFormal.{NAMESPACE}',
             'open ReductionRoute TypedGraphRoutes NumericRoutes','']
    nodes = prior.NODES | {PARTITION:'CliquePartitionWords.problem',RAW:'RawColorWords.problem',THREE:'RawColorWords.three'}
    names, ids, calls = [], [], []
    for row in selected(data,catalogue):
        assert approved_fallback(row,data), row['id']
        name, body = exact_declaration(row,nodes,previous.declaration_primitives(row,known))
        lines.extend(body)
        names.append(name)
        ids.append(row['id'])
        size = 'Small' if large_layout(row) else 'Live'
        calls.append(f'  RawColorProbes.route "{row["id"]}" {name} {name}_factor {qualifier(row["source"])+size}')
    lines.extend((f'end NPFormal.{NAMESPACE}',''))
    prelude = [f'import {NAMESPACE}', 'import RawColorProbes', f'open NPFormal NPFormal.{NAMESPACE}']
    for source,view,render in ((RAW,'rawView',lean_instance),(THREE,'threeView',lean_graph)):
        for size in ('Small','Live'):
            vals = ','.join(map(render,fixtures(source,large_layout=size=='Small')))
            prelude.append(f'def {qualifier(source)+size} := RawColorProbes.{view} [{vals}]')
        vals = ','.join(map(lean_instance,fixtures(source,direct=True)))
        prelude.append(f'def {qualifier(source)}Direct : List RawColorWords.Instance := [{vals}]')
    return '\n'.join(lines),('\n'.join(prelude),calls),names,ids
