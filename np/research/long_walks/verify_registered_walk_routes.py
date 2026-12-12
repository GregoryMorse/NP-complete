"""Replay LW02 discovery, complete small witness sets, and registered exact routes."""

from collections import Counter
from itertools import combinations
import json

from np.families.independent_sets import components, indices
from np.families.partitions import adjacency
from np.families.walks import LongestWalk
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.graphs import Graph
from np.lab import models, oracle_models
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.clique_partitions.verify_partition_cnf import image
from np.research.lean_checked_replay import checked_build
from np.routing import build_route, route_registry

from . import registered_walk_routes as recipes
from . import verify_walk_live as live
from .verify_walk_rejections import RECEIPT as REJECTIONS, inventory


RECEIPT = 'results/long-walk-registered-routes-lean.json'
BRIDGES = tuple('NPFormal.'+term for term in (
    'WalkComponents.step_ok','WalkComponents.unseen_decreases','WalkComponents.computed_done',
    'WalkComponents.labels_connected','WalkComponents.chosen_parent',
    'WalkForestCount.exact_at_root','WalkForestCount.small_components','WalkForestCount.forestCertificate',
    'WalkDispatch.build','WalkDispatch.tiny','WalkDispatch.rank',
    'WalkDispatch.pathSat','WalkDispatch.pathThree','WalkDispatch.cycleSat','WalkDispatch.cycleThree',
))
MINIMA = tuple('NPFormal.WalkSparseMinimum.'+term for term in (
    'rank_cube','rank_cube_narrow','decision','strict_lower','twoCode','exact_at_power','strict_at_power',
))
INPUTS = (
    'research/long_walks/registered_walk_routes.py','research/long_walks/verify_registered_walk_routes.py',
    'research/color_tables/raw_coloring_routes.py','research/clique_partitions/partition_cnf_routes.py',
    'formal/generate_numeric_routes.py','registry.py','routing.py','routes.json','reductions.json',
)


def small_graphs():
    for n in range(5):
        pairs = tuple(combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            yield Graph(n,tuple(e for j,e in enumerate(pairs) if mask & (1<<j)),False),mask


def packet(p):
    return dict(n=p.graph.nvertices,edges=list(map(list,p.graph.edges)),minimum=max(0,p.threshold))


def component_rows(g):
    adj = adjacency(g)
    groups = components(adj,(1<<g.nvertices)-1)
    return [(tuple(indices(group)),sum((adj[v]&group).bit_count() for v in indices(group))) for group in groups]


def expected_branch(p):
    n = p.graph.nvertices
    if p.minimum>n:
        return 'order'
    if n==1:
        return 'singleton'
    rows = component_rows(p.graph)
    if max((len(group) for group,_ in rows),default=0)<p.minimum:
        return 'component'
    if p.cyclic and all(arcs==2*(len(group)-1) for group,arcs in rows):
        return 'forest'
    return 'live' if p.graph.edges else 'rank'


def check_direct(entry, p, observed, report):
    built = build_reduction(entry['id'],p)
    f = built.target
    assert count_factor(built)==1
    assert observed['id']==entry['id'] and observed['source']==packet(p)
    branch = expected_branch(p)
    assert observed['branch']==branch
    assert observed['body']['target']==dict(n=f.nvars,clauses=list(map(list,f.clauses)))
    assert evaluate_formula(formula_spec(entry),entry,p)==predict_parameters(entry,p)==f.parameters
    originals = set(oracle_models(p))
    mapped = image(built,originals)
    complete = set(models(f))
    assert complete==set(mapped.values())
    assert all(built.encode(built.decode(w))==w for w in complete)
    assert sorted(observed['body']['witnesses'])==sorted([list(w),list(out),list(w)] for w,out in mapped.items())
    report[branch] += 1
    report['profiles'] += 1
    report['pairs'] += len(mapped)
    report['positive' if originals else 'negative'] += 1


def check_route(row, p, observed, report):
    built = build_route(row['id'],p)
    assert count_factor(built)==1
    assert observed['id']==row['id'] and observed['source']==packet(p)
    assert observed['factors']==[1]*len(row['steps'])
    originals = set(oracle_models(p))
    found = image(built,originals)
    assert sorted(observed['inverse'])==sorted([list(w),list(w)] for w in originals)
    q = built.target.parameters
    if q.get('witness_bits',13)<=12 or q.get('n_v',7)<=6:
        complete = set(models(built.target))
        assert complete==set(found.values())
        assert all(built.encode(built.decode(w))==w for w in complete)
        report['complete'] += 1
    report['profiles'] += 1
    report['pairs'] += len(found)
    report['positive' if originals else 'negative'] += 1


def check_two(width, observed):
    p = LongestWalk(Graph(2**width,(),False),-1)
    exact = build_reduction('LW02-longest-path-sat-direct',p)
    assert exact.target==CNF(width,())
    target = CNF(width+1,())
    assert observed['target']==dict(n=target.nvars,clauses=[]) and observed['width']==width
    source = {(i,) for i in range(p.graph.nvertices)}
    assert set(models(exact.target))==set(image(exact,source).values())
    seen = set()
    for (v,),tag,bits,back,recovered in observed['witnesses']:
        assert back==[v] and recovered==tag
        assert tuple(bits)==(bool(tag),*exact.encode((v,)))
        seen.add((v,tag,tuple(bits)))
    assert {(v,q) for v,q,_ in seen}=={(v,q) for v, in source for q in (0,1)}
    complete = set(models(target))
    assert complete=={bits for _,_,bits in seen} and len(complete)==2*len(source)>len(source)
    return len(complete)


def main():
    memory = limit_memory(1450)
    data,catalogue = registry(),route_registry()
    routes = recipes.selected(data,catalogue)
    program,(prelude,calls),names,ids = recipes.generate(data,catalogue)
    declarations = [*BRIDGES,*MINIMA,*(f'NPFormal.{recipes.NAMESPACE}.{name}{tail}' for name in names
                              for tail in ('','_factor','_witnesses'))]
    direct, composed = Counter(), Counter()
    tagged_pairs = 0
    graphs = list(small_graphs())
    with checked_build(
        live.ROOT, modules=recipes.IMPORTS,
        local_roots=(live.HERE,*(live.ROOT/'research'/p for p in (*live.LOCAL,'hamiltonian_ports','clique_partitions',
                                                                    'exact_cover_columns/formal'))),
        inputs=INPUTS, receipts=(REJECTIONS,'results/raw-coloring-cnf-lean.json'),
        namespace=recipes.NAMESPACE, generated=program, declarations=declarations,
    ) as (run, metadata):
        partitions = [f'  WalkDispatchProbes.partition {g.nvertices} {mask}' for g,mask in graphs]
        for seen,(g,mask) in zip(run(prelude,partitions,20),graphs,strict=True):
            labels,_,_,_ = inventory(g)
            rows = component_rows(g)
            restored = sorted(tuple(v for v,r in enumerate(seen['labels']) if r==root) for root in set(seen['labels']))
            assert restored==sorted(group for group,_ in rows)
            assert seen==dict(n=g.nvertices,mask=mask,labels=labels,
                              forest=all(arcs==2*(len(group)-1) for group,arcs in rows))
        widths = range(7)
        for seen,width in zip(run(prelude,[f'  WalkDispatchProbes.two {k}' for k in widths],7),widths,strict=True):
            tagged_pairs += check_two(width,seen)
        for entry in live.entries(data):
            opts = entry['options']
            cases = [LongestWalk(g,k,entry['source']) for g,_ in graphs
                     for k in dict.fromkeys((-2,g.nvertices,g.nvertices+1))]
            for i in range(0,len(cases),20):
                group = cases[i:i+20]
                profiles = [
                    f'  WalkDispatchProbes.direct "{entry["id"]}" {live.truefalse(p.cyclic)} '
                    f'{live.truefalse(opts["width_three"])} {live.truefalse(opts["domain_encoding"]=="compact")} '
                    f'{p.graph.nvertices} {live.mask(p)} {max(0,p.threshold)}' for p in group
                ]
                for seen,p in zip(run(prelude,profiles,20),group,strict=True):
                    check_direct(entry,p,seen,direct)
        for i in range(0,len(calls),6):
            cases = ((r,p) for r in routes[i:i+6] for p in recipes.fixtures(
                r['source'],large_layout=recipes.base.large_layout(r)))
            for seen,(r,p) in zip(run(prelude,calls[i:i+6],6),cases,strict=True):
                check_route(r,p,seen,composed)
    result = dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in routes},
                  direct_variants=list(recipes.steps(data)),memory=memory,peak_job_commit_bytes=peak_memory(),
                  replay=dict(partitions=len(graphs),direct=dict(direct),routes=dict(composed),
                              tagged=dict(profiles=len(widths),pairs=tagged_pairs)),**metadata)
    (live.ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(result['replay'],flush=True)


if __name__=='__main__':
    main()
