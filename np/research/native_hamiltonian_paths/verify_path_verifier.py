"""Replay both Hamiltonian path layout families and the registered exact compositions."""

import json
from pathlib import Path

from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.lab import models, oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.registry import build_reduction, registry
from np.research.clique_partitions.verify_partition_cnf import image
from np.research.hamiltonian_ports.verify_registered_sat_suffixes import LOCAL
from np.research.lean_checked_replay import checked_build
from np.routing import build_route, route_registry

from . import path_verifier_routes as recipes
from .path_verifier_compact import compact, division


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPT = 'results/hamiltonian-path-verifier-lean.json'
BRIDGES = tuple('NPFormal.'+name for name in (
    'PathVerifierRows.freePath','PathVerifierRows.fixedPath','PathVerifierRows.step_matrix',
    'PathVerifierRows.orientation_matrix','PathVerifierRows.pin_matrix','PathVerifierRows.matrixCodec',
    'PathVerifierCNF.index_value','PathVerifierCNF.has_arc','PathVerifierCNF.ends_differ','PathVerifierCNF.codec',
    'PathVerifierCNF.sat','PathVerifierCNF.threeSat','PathVerifierSizes.live_shape',
    'PathVerifierSizes.missing_raw','PathVerifierSizes.descending_count',
))
COMPARISONS = tuple('NPFormal.PathVerifierSizes.'+name for name in (
    'missing_savings','descending_savings','binary_savings',
)) + tuple('NPFormal.PathVerifierDivision.'+name for name in (
    'canonical_flip','twoPaths','strictCodec','strictThreeCodec','saved_reversal_rows',
))
INPUTS = (
    'research/native_hamiltonian_paths/path_verifier_routes.py',
    'research/native_hamiltonian_paths/path_verifier_compact.py',
    'research/native_hamiltonian_paths/verify_path_verifier.py',
    'encodings/functional.py','encodings/recipe_sizes.py','families/paths.py','rubin.py',
    'circuits.py','graphs.py','lab.py','solvers.py','routing.py','routes.json','reductions.json','formulas.py',
)


def packet(p):
    g = p.graph
    ends = [p.start,p.end] if hasattr(p,'start') else None
    return dict(graph=dict(n=g.nvertices,directed=g.directed,edges=list(map(list,g.edges))),ends=ends)


def cnf_packet(f):
    return dict(n=f.nvars,clauses=list(map(list,f.clauses)))


def sizes(p, narrow, trimmed=False):
    g = p.graph
    n = g.nvertices
    fixed = hasattr(p,'start')
    if n<=1:
        return (0,0,0,0)
    if not g.edges or fixed and p.start==p.end:
        return (0,1,0,0)
    q = n*(n-1)//2
    arcs = len(g.edges) if g.directed else 2*len(g.edges)
    missing = n*n-arcs-(n if trimmed else 0)
    orientation = 0 if g.directed else q+(0 if trimmed else n)
    binary = 2*n*q+(n-1)*missing+orientation
    extra = 2*n*max(n-3,0) if narrow else 0
    units = 2 if fixed else 0
    return (n*n+extra,2*n+binary+units+3*extra,2*n*n+2*binary+units+6*extra,min(n,3) if narrow else n)


def direct_profile(entry, p, observed, stats):
    built = build_reduction(entry['id'],p)
    narrow = entry['options']['width_three']
    target = built.target
    smaller = compact(p,target,width_three=narrow)
    assert observed['id']==entry['id'] and observed['source']==packet(p)
    assert evaluate_formula(formula_spec(entry),entry,p)==predict_parameters(entry,p)==target.parameters
    originals = set(oracle_models(p))
    found = image(built,originals)
    expected = sorted([list(w),list(out),list(w)] for w,out in found.items())
    for key, f, trimmed in [('registered',target,False),('compact',smaller,True)]:
        assert observed[key]['target']==cnf_packet(f)
        assert sizes(p,narrow,trimmed)==tuple(f.parameters[k] for k in ('n','m','L','k'))
        assert sorted(observed[key]['witnesses'])==expected
        complete = set(models(f))
        assert complete==set(found.values())
        assert all(built.encode(built.decode(w))==w for w in complete)
    if target.nvars:
        n = p.graph.nvertices
        removed = n*(n-1)+(0 if p.graph.directed else n)
        assert (smaller.nvars,len(smaller.clauses),smaller.parameters['L']) == (
            target.nvars,len(target.clauses)-removed,target.parameters['L']-2*removed)
    stats['profiles'] += 1
    stats['positive' if originals else 'negative'] += 1
    stats['pairs'] += len(found)
    stats['smaller'] += int(len(smaller.clauses)<len(target.clauses))


def route_profile(row, p, observed, stats):
    built = build_route(row['id'],p)
    assert count_factor(built)==1
    assert observed['id']==row['id'] and observed['source']==packet(p)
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


def division_profile(p, narrow, observed, stats):
    divided = division(p,width_three=narrow)
    key = f'K25-verifier-{recipes.UNDIRECTED}-{divided.target_id}'
    exact = compact(p,build_reduction(key,p).target,width_three=narrow)
    assert count_factor(divided)==2
    assert observed['source']==packet(p) and observed['target']==cnf_packet(divided.target)
    source = set(oracle_models(p))
    targets = set(models(divided.target))
    assert len(set(models(exact)))==recover_count(divided,len(targets))==len(source)
    rows = []
    for w in source:
        for tag in (0,1):
            output = encode_with_tag(divided,w,tag)
            back, recovered = decode_with_tag(divided,output)
            assert (back,recovered)==(w,tag)
            rows.append([list(w),tag,list(output),list(back),recovered])
    assert sorted(rows)==sorted(observed['witnesses'])
    assert targets=={tuple(row[2]) for row in rows}
    n = p.graph.nvertices
    saved = n*(n-1)//2 if p.graph.edges else 0
    assert divided.target.nvars==exact.nvars
    assert len(divided.target.clauses)==len(exact.clauses)-saved
    assert divided.target.parameters['L']==exact.parameters['L']-2*saved
    stats['profiles'] += 1
    stats['pairs'] += len(rows)
    if source:
        assert len(targets)>len(source) and saved>0
        stats['strict_positive'] += 1


def main():
    memory = limit_memory(1450)
    data,catalogue = registry(),route_registry()
    routes = recipes.selected(data,catalogue)
    program,(prelude,calls),names,ids = recipes.generate(data,catalogue)
    declarations = [*BRIDGES,*COMPARISONS,*(f'NPFormal.{recipes.NAMESPACE}.{name}{tail}' for name in names
                                            for tail in ('','_factor','_witnesses'))]
    entries = {r['id']:r for r in data['implementations']}
    direct = dict(profiles=0,positive=0,negative=0,pairs=0,smaller=0)
    composed = dict(profiles=0,positive=0,negative=0,pairs=0,complete=0)
    strict = dict(profiles=0,pairs=0,strict_positive=0)
    with checked_build(
        ROOT, modules=recipes.IMPORTS,
        local_roots=(HERE,*(ROOT/'research'/p for p in (*LOCAL,'hamiltonian_ports','clique_partitions','exact_cover_columns/formal'))),
        inputs=INPUTS, receipts=('results/raw-coloring-cnf-lean.json',),
        namespace=recipes.NAMESPACE, generated=program, declarations=declarations,
    ) as (run, metadata):
        for key,(source,target,*_) in recipes.STEPS.items():
            cases = recipes.fixtures(source,direct=True)
            for i in range(0,len(cases),12):
                batch = cases[i:i+12]
                values = ','.join(recipes.lean_direct(p,source) for p in batch)
                call = f'  PathVerifierProbes.direct "{key}" {str(target=="3sat").lower()} [{values}]'
                for observed,p in zip(run(prelude,[call],1),batch,strict=True):
                    direct_profile(entries[key],p,observed,direct)
        undirected = [p for p in recipes.fixtures(recipes.UNDIRECTED,direct=True) if p.graph.nvertices>=2]
        for narrow in (False,True):
            cases = [f'  PathVerifierProbes.divide {str(narrow).lower()} {p.graph.nvertices} {recipes.graph_mask(p)} (by decide)'
                     for p in undirected]
            for observed,p in zip(run(prelude,cases,4),undirected,strict=True):
                division_profile(p,narrow,observed,strict)
        for i in range(0,len(calls),4):
            cases = ((r,p) for r in routes[i:i+4] for p in recipes.fixtures(
                r['source'],large_layout=recipes.base.large_layout(r)))
            for observed,(row,p) in zip(run(prelude,calls[i:i+4],4),cases,strict=True):
                route_profile(row,p,observed,composed)
    report = dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in routes},
                  direct_variants=list(recipes.STEPS),replay=dict(direct=direct,routes=composed,division=strict),
                  memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(report['replay'],flush=True)


if __name__=='__main__':
    main()
