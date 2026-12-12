"""Registry-matched typed routes through the LW02 dispatch."""

from itertools import combinations

from np.families.walks import LongestWalk
from np.formal.generate_numeric_routes import exact_declaration, validate_primitives
from np.graphs import Graph
from np.research.clique_partitions.partition_cnf_routes import declaration_primitives
from np.research.color_tables import raw_coloring_routes as base
from np.research.set_matching import registered_matching_ilp as prior
from np.routing import approved_fallback

from . import verify_walk_live as live


NAMESPACE = 'RegisteredWalkRoutes'
IMPORTS = (*base.IMPORTS[:-2], 'WalkDispatchProbes')
NODES = prior.NODES | {base.PARTITION: 'CliquePartitionWords.problem'}
VIEWS = {'longest-path': 'pathView', 'longest-cycle': 'cycleView'}


def steps(data):
    rows = {}
    for row in live.entries(data):
        opts = row['options']
        walk = 'cycle' if row['source']=='longest-cycle' else 'path'
        term = (f'WalkDispatch.{walk}Three' if opts['width_three'] else
                f'(WalkDispatch.{walk}Sat {live.truefalse(opts["domain_encoding"]=="compact")})')
        rows[row['id']] = (row['source'],row['target'],row['function'],opts,term)
    return rows


def selected(data, catalogue):
    frontends = steps(data)
    known = base.primitives(data) | frontends
    routes = [r for r in catalogue['routes'] if r['counting']=='bijective' and r['steps'][0] in frontends]
    assert all(set(r['steps']) <= known.keys() for r in routes)
    return routes


def fixtures(source, large_layout=False):
    cyclic = source=='longest-cycle'
    layouts = [(0,(),-2), (3,((0,1),(1,2)),3)] if cyclic else [(0,(),-2), (1,(),0)]
    if not large_layout:
        layouts.append((3,tuple(combinations(range(3),2)),3) if cyclic else (2,((0,1),),-2))
    return [LongestWalk(Graph(n,edges,False),threshold,source) for n,edges,threshold in layouts]


def lean_instance(p):
    return f'WalkCNFProbes.input {p.graph.nvertices} {live.mask(p)} {max(0,p.threshold)}'


def generate(data, catalogue):
    known = base.primitives(data) | steps(data)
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
        stage = 'Small' if base.large_layout(row) else 'Live'
        calls.append(f'  RawColorProbes.route "{row["id"]}" {name} {name}_factor {VIEWS[row["source"]]+stage}')
    lines.extend((f'end NPFormal.{NAMESPACE}',''))
    prelude = [f'import {NAMESPACE}',f'open NPFormal NPFormal.{NAMESPACE}']
    for source,view in VIEWS.items():
        for stage in ('Small','Live'):
            vals = ','.join(lean_instance(p) for p in fixtures(source,large_layout=stage=='Small'))
            prelude.append(f'def {view+stage} := WalkDispatchProbes.{view} [{vals}]')
    return '\n'.join(lines),('\n'.join(prelude),calls),names,ids
