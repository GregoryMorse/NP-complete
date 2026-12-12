"""Verify GD01, its fixed-label size bound, and all composed GD01 fallbacks."""

from collections import Counter
import json
from pathlib import Path

from np.classic import VertexSubset
from np.formal.check_subset_destinations import graph_cases, samples, subset_case
from np.formal.generate_numeric_routes import exact_declaration, validate_primitives
from np.formal.generate_subset_destinations import NODES, PRIMITIVES
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.clique_partitions.verify_partition_cnf import image
from np.research.lean_checked_replay import checked_build
from np.routing import approved_fallback, build_route, route_registry


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPT = 'results/graph-deletion-cover-to-directed-lean.json'
NAMESPACE = 'RegisteredCoverToDirected'
PROBE = 'CoverToDirectedDeletionProbes'
DEST = 'directed-feedback-vertex-set'
STEP = ('vertex-cover',DEST,'cover_to_directed_deletion',{},'CoverToDirectedDeletion.reduction')
BRIDGES = tuple('NPFormal.CoverToDirectedDeletion.'+name for name in (
    'acyclic_iff_cover','reduction','sizes','missing_arc','cover_pair','required_arc','arc_minimum',
))
INPUTS = (
    'research/graph_deletion/verify_cover_to_directed.py','transforms/deletions.py',
    'families/deletions.py','families/set_matching.py','classic.py','graphs.py','lab.py',
    'formal/check_subset_destinations.py','formal/generate_subset_destinations.py',
    'formal/generate_numeric_routes.py','registry.py','routing.py','routes.json','reductions.json','formulas.py',
)


def selected(catalogue):
    return [r for r in catalogue['routes'] if r['counting']=='bijective' and r['steps'][-1]=='GD01']


def generate(data, catalogue):
    nodes = NODES | {DEST: 'CoverToDirectedDeletion.problem'}
    known = PRIMITIVES | {'GD01': STEP}
    validate_primitives(data,known)
    lines = [f'import {PROBE}','set_option autoImplicit false','set_option warningAsError true',
             f'namespace NPFormal.{NAMESPACE}','open ReductionRoute TypedGraphRoutes NumericRoutes']
    names, ids, calls = [], [], []
    for row in selected(catalogue):
        assert approved_fallback(row,data)
        name, code = exact_declaration(row,nodes,known)
        view = 'SetPackingProbes.packingView' if row['source']=='set-packing' else (
            '(CSPRouteProbes.subsetView .independent)' if row['source']=='independent-set' else
            '(CSPRouteProbes.subsetView .clique)')
        lines.extend(code)
        names.append(name)
        ids.append(row['id'])
        calls.append(f'  {PROBE}.route "{row["id"]}" {name} {name}_factor {view}')
    lines.extend([f'end NPFormal.{NAMESPACE}',''])
    prelude = f'import {NAMESPACE}\nopen NPFormal NPFormal.{NAMESPACE}'
    return '\n'.join(lines),(prelude,calls),names,ids


def packet(p):
    if isinstance(p,VertexSubset):
        return dict(n=p.graph.nvertices,edges=list(map(list,p.graph.edges)),bound=p.threshold)
    return dict(universe=p.universe,sets=list(map(list,p.sets)),bound=p.threshold)


def encode_bits(bits):
    return sum(int(bit)<<i for i,bit in enumerate(bits))


def check(identifier, p, built, observed, report, length):
    t = built.target
    expected = dict(graph=dict(n=t.graph.nvertices,directed=True,edges=list(map(list,t.graph.edges))),
                    bound=t.threshold,thresholdBits=t.parameters['b_k'],vertexIdBits=t.parameters['vertex_id_bits'])
    assert observed['id']==identifier and observed['source']==packet(p) and observed['target']==expected
    assert observed['factors']==[1]*length and count_factor(built)==1
    originals = set(oracle_models(p))
    found = image(built,originals)
    complete = set(oracle_models(t))
    assert complete==set(found.values()) and all(built.encode(built.decode(w))==w for w in complete)
    expected_pairs = sorted([encode_bits(w),encode_bits(out),encode_bits(w)] for w,out in found.items())
    assert sorted(observed['witnesses'])==expected_pairs
    report['profiles'] += 1
    report['pairs'] += len(found)
    report['positive' if originals else 'negative'] += 1


def main():
    memory = limit_memory(1450)
    data,catalogue = registry(),route_registry()
    routes = selected(catalogue)
    program,(prelude,calls),names,ids = generate(data,catalogue)
    declarations = [*BRIDGES,*(f'NPFormal.{NAMESPACE}.{name}{tail}' for name in names
                              for tail in ('','_factor','_witnesses'))]
    entry = next(r for r in data['implementations'] if r['id']=='GD01')
    direct, composed = Counter(), Counter()
    with checked_build(
        ROOT, modules=(PROBE,), local_roots=(HERE,), inputs=INPUTS, receipts=(),
        namespace=NAMESPACE, generated=program, declarations=declarations,
    ) as (run, metadata):
        values = list(graph_cases())
        for i in range(0,len(values),24):
            batch = values[i:i+24]
            instances = ','.join(f'{PROBE}.input {n} {mask} ({bound})' for n,mask,bound in batch)
            for seen,(n,mask,bound) in zip(run(prelude,[f'  {PROBE}.direct [{instances}]'],1),batch,strict=True):
                graph = subset_case(n,mask,bound).graph
                p = VertexSubset(graph,bound,'vertex-cover')
                built = build_reduction('GD01',p)
                assert (built.target.graph.nvertices,len(built.target.graph.edges))==(n,2*len(graph.edges))
                assert evaluate_formula(formula_spec(entry),entry,p)==predict_parameters(entry,p)==built.target.parameters
                check('GD01',p,built,seen,direct,1)
        cases = ((r,p) for r in routes for p in samples(r['source']))
        for seen,(r,p) in zip(run(prelude,calls,3),cases,strict=True):
            check(r['id'],p,build_route(r['id'],p),seen,composed,len(r['steps']))
    result = dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in routes},
                  replay=dict(direct=dict(direct),routes=dict(composed)),memory=memory,
                  peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(result['replay'],flush=True)


if __name__=='__main__':
    main()
