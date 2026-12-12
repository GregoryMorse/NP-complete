"""Registry-matched declarations for the one-hot Hamiltonian path frontend."""

from itertools import combinations

from np.families.paths import STPath
from np.formal.generate_numeric_routes import exact_declaration, validate_primitives
from np.graphs import Graph
from np.research.clique_partitions.partition_cnf_routes import declaration_primitives
from np.research.color_tables import raw_coloring_routes as base
from np.research.set_matching import registered_matching_ilp as prior
from np.rubin import HamiltonianPath
from np.routing import approved_fallback


NAMESPACE = 'RegisteredPathVerifier'
IMPORTS = (*base.IMPORTS[:-2], 'PathVerifierProbes')
DIRECTED, UNDIRECTED, FIXED = 'directed-hamiltonian-path', 'undirected-hamiltonian-path', 'st-directed-hamiltonian-path'
NODES = prior.NODES | {base.PARTITION: 'CliquePartitionWords.problem'}
VIEWS = {
    DIRECTED: ('freeView', 'PathVerifierRows.freePath'),
    UNDIRECTED: ('undirectedView', '(PathVerifierProbes.undirected.trans PathVerifierRows.freePath)'),
    FIXED: ('fixedView', 'PathVerifierRows.fixedPath'),
}
STEPS = {
    f'K25-verifier-{source}-{target}': (source, target, 'domain_to_cnf',
        {'source_id': source, 'width_three': target=='3sat'}, f'{adapter}.trans (PathVerifierCNF.{compiler} false)')
    for source,(_,adapter) in VIEWS.items() for target,compiler in (('sat','sat'),('3sat','threeSat'))
}


def primitives(data):
    return base.primitives(data) | STEPS


def selected(data, catalogue):
    known = primitives(data)
    return [r for r in catalogue['routes'] if r['counting']=='bijective' and
            r['steps'][0] in STEPS and set(r['steps'])<=known.keys()]


def positions(n, directed):
    if directed:
        return tuple((a,b) for a in range(n) for b in range(n) if a!=b)
    return tuple(combinations(range(n), 2))


def instance(source, n, edges, start=0, finish=0):
    g = Graph(n,tuple(edges),source!=UNDIRECTED)
    return STPath(g,start,finish) if source==FIXED else HamiltonianPath(g)


def fixtures(source, direct=False, large_layout=False):
    fixed = source==FIXED
    cases = [instance(source,1 if fixed else 0,()),instance(source,2,(),0,1)]
    if not large_layout:
        cases.append(instance(source,2,((0,1),),0,1))
    if not direct:
        return cases
    for n in range(1,4):
        domain = positions(n,source!=UNDIRECTED)
        endpoints = ((0,0),(0,n-1),(n-1,0)) if fixed and n>1 else ((0,0),)
        masks = range(1<<len(domain)) if not fixed or n<3 else (0,1,3,7,9,16,24,27,42,63)
        for mask in masks:
            es = [e for i,e in enumerate(domain) if mask & (1<<i)]
            cases.extend(instance(source,n,es,s,t) for s,t in endpoints)
    cases.append(instance(source,4,positions(4,source!=UNDIRECTED),1,3))
    return list(dict.fromkeys(cases))


def graph_mask(p):
    g = p.graph
    edges = set(g.edges)
    return sum(1<<i for i,e in enumerate(positions(g.nvertices,g.directed)) if e in edges)


def lean_graph(p):
    g = p.graph
    return f'Testing.GraphCases.graph {g.nvertices} {str(g.directed).lower()} {graph_mask(p)}'


def lean_instance(p, source):
    g = lean_graph(p)
    if source==FIXED:
        return f'⟨{g},⟨{p.start},by decide⟩,⟨{p.end},by decide⟩⟩'
    if source==UNDIRECTED:
        return f'⟨{g},rfl⟩'
    return g


def lean_direct(p, source):
    if source==FIXED:
        return f'PathVerifierRows.fixedPath.map ({lean_instance(p,source)})'
    return f'PathVerifierRows.freePath.map ({lean_graph(p)})'


def generate(data, catalogue):
    known = primitives(data)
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
        size = 'Small' if base.large_layout(row) else 'Live'
        calls.append(f'  RawColorProbes.route "{row["id"]}" {name} {name}_factor {VIEWS[row["source"]][0]+size}')
    lines.extend((f'end NPFormal.{NAMESPACE}',''))
    prelude = [f'import {NAMESPACE}',f'open NPFormal NPFormal.{NAMESPACE}']
    for source,(view,_) in VIEWS.items():
        for size in ('Small','Live'):
            vals = ','.join(lean_instance(p,source) for p in fixtures(source,large_layout=size=='Small'))
            prelude.append(f'def {view+size} := PathVerifierProbes.{view} [{vals}]')
    return '\n'.join(lines),('\n'.join(prelude),calls),names,ids
