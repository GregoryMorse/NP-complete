"""Check GM03’s retained graph and first-use palette anchors."""

from collections import Counter
from itertools import product
import json

from np.families.color_lists import ListColoring3
from np.formulas import predict_parameters
from np.graphs import Graph
from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction, registry
from np.research.lean_checked_replay import checked_build

from .verify import HERE, ROOT


RECEIPT = 'results/list-precolor-lean.json'
DECLARATIONS = ('NPFormal.ListPaletteDomains.member_iff','NPFormal.ListPaletteDomains.empty_iff') + tuple(
    'NPFormal.ListPrecolorReduction.'+name for name in (
        'anchor_fixed','anchor_exists','edge_member','extend_valid','restrict_valid','reduction',
        'live_dimensions','fresh_minimum',
    ))
INPUTS = ('research/color_tables/verify_list_precolor.py','transforms/graph_maps.py','graphs.py',
          'families/color_lists.py','families/coloring.py','formulas.py','encodings/graph_map_sizes.py',
          'registry.py','reductions.json','reduction_formulas.json')


def fixtures():
    domains = tuple(tuple(c for c in range(3) if mask & (1 << c)) for mask in range(8))
    yield ListColoring3(Graph(0,(),False),())
    for edges in ((),((0,1),)):
        for rows in product(domains,repeat=2):
            yield ListColoring3(Graph(2,edges,False),rows)
    # One anchor per requested color, repeated requests, and nonfirst adjacent pins.
    yield ListColoring3(Graph(3,(),False),((1,2),(0,2),(0,1)))
    yield ListColoring3(Graph(3,((0,1),),False),((1,2),(1,2),(0,)))
    yield ListColoring3(Graph(3,((1,2),),False),((0,),(0,),(1,2)))
    yield ListColoring3(Graph(4,((0,2),(1,3)),False),((0,),(1,),(1,2),(0,2)))


def lean_instance(p):
    n = p.graph.nvertices
    es = '['+','.join(f'({a},{b})' for a,b in p.graph.edges)+']'
    rows = '['+','.join('['+','.join(map(str,row))+']' for row in p.lists)+']'
    return f'instanceOf {n} {es} {rows} (by decide) (by decide) (by decide) (by decide)'


def check(p, observed, entry, report):
    r = build_reduction(entry['id'],p)
    q = r.target
    assert predict_parameters(entry,p)==q.parameters and r.predicted_size==q.size
    assert observed['source']==dict(n=p.graph.nvertices,edges=list(map(list,p.graph.edges)),lists=list(map(list,p.lists)))
    assert observed['target']==dict(n=q.graph.nvertices,edges=list(map(list,q.graph.edges)),fixed=list(map(list,q.fixed)))
    assert observed['complete'] and observed['factors']==[1]
    original = set(oracle_models(p))
    target = set(oracle_models(q))
    forward, reverse = set(), set()
    for w in original:
        out = r.encode(w)
        assert out in target and r.decode(out)==w
        forward.add((w,out,w))
        reverse.add((out,w,out))
    assert {out for out,_,_ in reverse}==target
    for direction, expected in (('forward',forward),('reverse',reverse)):
        assert {tuple(map(tuple,row)) for row in observed[direction]}==expected
    report['profiles'] += 1
    report['witness_pairs'] += len(forward)
    report['positive' if forward else 'negative'] += 1


def main():
    memory = limit_memory(1450)
    namespace = 'AuditedListPrecolor'
    program = '''import ListPrecolorReduction
import ColorTableProbes
namespace AuditedListPrecolor
open NPFormal ColorTableBridge ReductionRoute

def instanceOf (n : Nat) (edges : List (Fin n × Fin n)) (rows : List (List Nat))
    (forward : edges.all (fun e => decide (e.1.val<e.2.val))=true) (distinct : edges.Nodup)
    (unique : ∀ i : Fin n,(rows[i.val]?.getD []).Nodup)
    (labels : ∀ i : Fin n,(rows[i.val]?.getD []).all (fun c => decide (c<3))=true) : Lists :=
  ⟨⟨n,edges,fun e h => of_decide_eq_true (List.all_eq_true.mp forward e h),distinct⟩,
    fun i => rows[i.val]?.getD [],unique,
    fun i c h => of_decide_eq_true (List.all_eq_true.mp (labels i) c h)⟩

def route : Route listsProblem precoloredProblem := .cons ListPrecolorReduction.reduction.toUniform (.identity _)

def replay (cases : List Lists) : IO Unit :=
  CSPRouteProbes.probes "GM03" route (fun _ => rfl) (ColorTableProbes.listView cases) (ColorTableProbes.preView [])
end AuditedListPrecolor
'''
    cases = list(fixtures())
    entry = next(row for row in registry()['implementations'] if row['id']=='GM03')
    report = Counter()
    calls = ['  replay ['+', '.join('('+lean_instance(p)+')' for p in cases[i:i+9])+']' for i in range(0,len(cases),9)]
    prelude = f'import {namespace}\nopen {namespace}\n'
    with checked_build(ROOT,modules=('ListPrecolorReduction','ColorTableProbes'),inputs=INPUTS,receipts=(),
                       local_roots=(HERE,),namespace=namespace,generated=program,declarations=DECLARATIONS) as (run, metadata):
        for p,seen in zip(cases,run(prelude,calls,1),strict=True):
            check(p,seen,entry,report)
    result = dict(successful=True,replay=dict(report),memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(result['replay'],flush=True)


if __name__=='__main__':
    main()
