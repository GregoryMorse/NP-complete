"""Replay the raw coloring compiler, rank reference and exact route declarations."""

import json
from pathlib import Path

from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.lab import models, oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.clique_partitions.verify_partition_cnf import image
from np.research.hamiltonian_ports.verify_registered_sat_suffixes import LOCAL
from np.research.lean_checked_replay import checked_build
from np.routing import build_route, route_registry

from . import raw_coloring_routes as recipes
from .edgeless_rank import reference


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPT = 'results/raw-coloring-cnf-lean.json'
BRIDGES = tuple('NPFormal.'+name for name in (
    'RawColorWords.includeThree','RawColorWords.rawCodec','RawColorWords.complete_palette',
    'RawColorGates.parities','RawColorGates.edge','RawColorGates.compare','RawColorGates.run',
    'RawColorCNF.domain_test','RawColorCNF.edge_test','RawColorCNF.valid','RawColorCNF.live',
    'RawColorCNF.sat','RawColorCNF.threeSat','RawColorSizes.complete_iff_count','RawColorSizes.live_parameters',
))
MINIMA = tuple('NPFormal.RawColorRank.'+name for name in (
    'sourceRank','rank_value','exact','tagged','exact_lower','tagged_lower','double_width','power_cube',
))
INPUTS = (
    'research/color_tables/raw_coloring_routes.py','research/color_tables/verify_raw_coloring.py',
    'research/color_tables/edgeless_rank.py','research/clique_partitions/verify_partition_cnf.py',
    'families/coloring.py','encodings/functional.py','encodings/recipe_sizes.py','circuits.py',
    'lab.py','solvers.py','routing.py','routes.json','reductions.json','formulas.py',
)


def graph_packet(p):
    return dict(n=p.graph.nvertices,bound=p.colors,edges=list(map(list,p.graph.edges)))


def cnf_packet(f):
    return dict(n=f.nvars,clauses=list(map(list,f.clauses)))


def analytic_sizes(p, narrow):
    n,m,k = p.graph.nvertices,len(p.graph.edges),p.colors
    if not n:
        return (0,0,0)
    if not k or k<n and m==n*(n-1)//2:
        return (0,1,0)
    b = max(1,(k-1).bit_length())
    d = n if k < (1 << b) else 0
    z = b-(k-1).bit_count()
    s = max(b-2,0) if narrow else 0
    return (n*b+1+d*(b-1)+m*(b+1+s),1+d*(3*(b-1)+z)+m*(5*b+2+3*s),
            1+d*(7*(b-1)+2*z)+m*(15*b+2+6*s))


def direct_profile(entry, p, observed, stats):
    built = build_reduction(entry['id'],p)
    f = built.target
    assert observed['id']==entry['id'] and observed['source']==graph_packet(p)
    assert observed['target']==cnf_packet(f)
    assert evaluate_formula(formula_spec(entry),entry,p)==predict_parameters(entry,p)==f.parameters
    assert analytic_sizes(p,entry['options']['width_three'])==tuple(f.parameters[k] for k in ('n','m','L'))
    stats['profiles'] += 1
    if p.colors**p.graph.nvertices>4096:
        assert not observed['witnesses']
        stats['size_only'] += 1
        return
    originals = set(oracle_models(p))
    found = image(built,originals)
    complete = set(models(f))
    assert complete==set(found.values())
    assert all(built.encode(built.decode(w))==w for w in complete)
    assert sorted(observed['witnesses'])==sorted([list(w),list(out),list(w)] for w,out in found.items())
    stats['complete'] += 1
    stats['positive' if originals else 'negative'] += 1
    stats['pairs'] += len(found)


def route_profile(row, p, observed, stats):
    built = build_route(row['id'],p)
    assert count_factor(built)==1
    assert observed['id']==row['id'] and observed['source']==graph_packet(p)
    assert observed['factors']==[1]*len(row['steps'])
    originals = set(oracle_models(p))
    found = image(built,originals)
    assert sorted(observed['inverse'])==sorted([list(w),list(w)] for w in originals)
    q = built.target.parameters
    small = q['witness_bits']<=12 if 'witness_bits' in q else q.get('n_v',7)<=6
    if small:
        complete = set(models(built.target))
        assert complete==set(found.values())
        assert all(built.encode(built.decode(w))==w for w in complete)
        stats['complete'] += 1
    stats['profiles'] += 1
    stats['positive' if originals else 'negative'] += 1
    stats['pairs'] += len(found)


def reference_profile(p, q, observed, stats):
    f,encode,decode=reference(p,q)
    originals=set(oracle_models(p))
    assert observed['source']==graph_packet(p) and observed['target']==cnf_packet(f)
    outputs=set(models(f))
    records=[]
    for w in originals:
        for tag in range(q):
            bits=encode(w,tag)
            back, recovered=decode(bits)
            assert (back,recovered)==(w,tag) and bits in outputs
            records.append([list(w),tag,list(bits),list(back),recovered])
    assert sorted(records)==sorted(observed['witnesses'])
    assert outputs=={tuple(r[2]) for r in records}
    assert len(outputs)==q*len(originals)
    for bits in outputs:
        assert encode(*decode(bits))==bits
    stats['profiles']+=1
    stats['outputs']+=len(outputs)
    if q==1:
        base=build_reduction('K25-verifier-graph-coloring-sat',p)
        assert f.nvars<=base.target.nvars
        stats['smaller_than_registered']+=int(f.nvars<base.target.nvars)
    else:
        assert len(outputs)>len(originals)
        if q==2:
            assert f.nvars==reference(p)[0].nvars+1
        stats['strict_profiles']+=1


def main():
    memory=limit_memory(1450)
    data,catalogue=registry(),route_registry()
    routes=recipes.selected(data,catalogue)
    program,(prelude,calls),names,ids=recipes.generate(data,catalogue)
    declarations=[*BRIDGES,*MINIMA,*(f'NPFormal.{recipes.NAMESPACE}.{name}{tail}' for name in names
                                   for tail in ('','_factor','_witnesses'))]
    entries={r['id']:r for r in data['implementations']}
    base=dict(profiles=0,positive=0,negative=0,complete=0,pairs=0)
    direct=dict(base,size_only=0)
    composed=base.copy()
    optim=dict(profiles=0,outputs=0,strict_profiles=0,smaller_than_registered=0)
    with checked_build(
        ROOT, modules=(*recipes.IMPORTS,*recipes.PROBE_IMPORTS),
        local_roots=(HERE,ROOT/'research/clique_partitions',ROOT/'research/exact_cover_columns/formal',
                     *(ROOT/'research'/p for p in ('hamiltonian_ports',*LOCAL))),
        inputs=INPUTS, receipts=('results/clique-partitions-lean.json','results/matching-ilp-lean.json'),
        namespace=recipes.NAMESPACE, generated=program, declarations=declarations,
    ) as (run, metadata):
        primitive_calls=[f'  RawColorProbes.direct "{key}" {str(target=="3sat").lower()} {recipes.qualifier(src)}Direct'
                         for key,(src,target,*_) in recipes.STEPS.items()]
        examples=((entries[key],p) for key,(src,*_) in recipes.STEPS.items() for p in recipes.fixtures(src,direct=True))
        for observed,(entry,p) in zip(run(prelude,primitive_calls,1),examples,strict=True):
            direct_profile(entry,p,observed,direct)
        rank_fixtures=[(p,q) for p in recipes.reference_fixtures() for q in (1,2,3)]
        rank_calls=[
            f'  RawColorProbes.reference (RawColorWords.Instance.mk ({recipes.lean_graph(p)}) {p.colors}) '
            f'(by decide) (by decide) {q} (by decide)' for p,q in rank_fixtures
        ]
        for start in range(0,len(rank_calls),4):
            for observed,(p,q) in zip(run(prelude,rank_calls[start:start+4],4),rank_fixtures[start:start+4],strict=True):
                reference_profile(p,q,observed,optim)
        for start in range(0,len(calls),4):
            cases=((r,p) for r in routes[start:start+4] for p in recipes.fixtures(r['source'],large_layout=recipes.large_layout(r)))
            for observed,(r,p) in zip(run(prelude,calls[start:start+4],4),cases,strict=True):
                route_profile(r,p,observed,composed)
    report=dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in routes},
                direct_variants=list(recipes.STEPS),replay=dict(direct=direct,routes=composed,rank=optim),
                memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(report['replay'],flush=True)


if __name__=='__main__':
    main()
