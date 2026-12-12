"""Replay the exact and strict vertex–edge frontiers and check their counts."""

import json
from itertools import combinations, product
from math import comb

from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.lean_checked_replay import checked_build

from . import fifteen_subset_frontier as frontier
from .verify_subset_small import RECEIPT as SMALL
from .verify_subsets import CHOICE_IDS, LOCAL, ROOT, WALK_IDS, cases, extra_case, inventory, target_packet


RECEIPT = 'results/ranked-choice-fifteen-subset-frontier-lean.json'
NAMESPACE = 'AuditedSubsetEdgeFrontier'
DESTINATIONS = ('independent-set', 'vertex-cover')
PROFILES = ((0,3),(0,4),(0,6),(0,7),(1,5),(1,6),(1,7),(2,6),(2,7),(2,16),(2,17),
            (3,7),(3,9),(3,14),(3,15),(3,22),(3,23),(4,24),(12,34))
DECLARATIONS = tuple('NPFormal.' + name for name in (
    'MemoThresholdRank.fast_eq', 'MemoThresholdRank.lazySum', 'MemoThresholdRank.rank',
    'CoreThresholdRank.next', 'CoreThresholdRank.rank',
    'SparseSubsetLayouts.independent', 'SparseSubsetLayouts.edge_list', 'SparseSubsetLayouts.target_count',
    'SparseSubsetLayouts.target_order', 'SparseSubsetLayouts.target_edges', 'SparseSubsetLayouts.target_threshold',
    'SparseSubsetLayouts.size_formula', 'SparseSubsetLayouts.realize_spectrum', 'SubsetEdgeFrontier.eligible_iff',
    'SubsetEdgeFrontier.spanning', 'SubsetEdgeFrontier.complete', 'SubsetEdgeFrontier.minimal',
    'SubsetEdgeFrontier.cutoff_edgeless', 'SubsetEdgeFrontier.complete_unbounded',
    'SubsetEdgeFrontier.exact', 'SubsetEdgeFrontier.divisor_gt_one', 'SubsetEdgeFrontier.strict',
))

PROGRAM = '''
import SubsetEdgeFrontier
import Lean.Data.Json
namespace AuditedSubsetEdgeFrontier
open Lean NPFormal SubsetEdgeFrontier
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

def points (q : Nat) : List (Fin q) :=
  if q≤240 then List.finRange q else
    [0,1,q/2,q-2,q-1].filterMap fun j => if h : j<q then some ⟨j,h⟩ else none

def targetData (p : SubsetDuality.Instance) : Json := Json.mkObj [
  ("n",toJson p.graph.n),("threshold",toJson p.bound),
  ("edges",toJson ((ThreeColorExtension.edges p.graph).map (fun (u,v) => [u.val,v.val])))]

def packet (kind : SubsetDuality.Kind) (b : Nat) (l : Layout) : Json :=
  let e := code kind l
  let d := factor b (count l)
  let data := (points (count l)).map fun i =>
    let word := e.encode i
    let back := e.decode word
    Json.arr #[toJson (i.val/d),toJson (i.val%d),toJson (List.ofFn word.val),
      toJson (back.val/d),toJson (back.val%d)]
  Json.mkObj [("target",targetData (target kind l)),("factor",toJson d),
    ("count",toJson (count l)),("pairs",toJson data)]

def scans (b cap : Nat) (strict : Bool) : Json :=
  let ls := frontier b strict cap
  Json.mkObj [("independent-set",toJson (ls.map (packet .independent b))),
    ("vertex-cover",toJson (ls.map (packet .cover b)))]

def probe (b cap : Nat) : IO Unit := do
  IO.println (Json.mkObj [("exact",scans b cap false),("strict_division",scans b cap true)]).compress

end AuditedSubsetEdgeFrontier
'''


def shape_count(target):
    """Use a separate binomial sum on every assignment to edge endpoints."""
    graph = target.graph
    needed = target.threshold if target.kind == 'independent-set' else graph.nvertices-target.threshold
    support = sorted({i for edge in graph.edges for i in edge})
    free = graph.nvertices-len(support)
    total = 0
    for bits in product((False,True),repeat=len(support)):
        w = dict(zip(support,bits,strict=True))
        if all(not (w[a] and w[b]) for a,b in graph.edges):
            total += sum(comb(free,k) for k in range(max(0,needed-sum(bits)),free+1))
    return total


def check(source, b, cap, unrank, observed, stats):
    q = 15 << b
    for contract in ('exact', 'strict_division'):
        strict = contract == 'strict_division'
        for kind in DESTINATIONS:
            routes = frontier.build(source, kind=kind, max_vertices=cap, contract=contract)
            rows = {json.dumps(r['target'],sort_keys=True): r for r in observed[contract][kind]} if observed else {}
            if observed:
                assert {json.dumps(target_packet(r.target),sort_keys=True) for r in routes} == rows.keys()
            for r in routes:
                key = json.dumps(target_packet(r.target),sort_keys=True)
                count, d = shape_count(r.target), count_factor(r)
                assert ((d>1) if strict else (d==1)) and recover_count(r,count)==q
                assert r.predicted_size == r.target.size
                stats['counted_targets'] += 1
                ids = range(count) if count<=240 else (0,1,count//2,count-2,count-1)
                if observed:
                    assert rows[key]['count'] == count and rows[key]['factor'] == d
                pairs = []
                images = set()
                for j in ids:
                    i, tag = divmod(j,d)
                    w = unrank(i)
                    word = encode_with_tag(r,w,tag)
                    assert decode_with_tag(r,word)==(w,tag)
                    pairs.append([i,tag,list(word),i,tag])
                    images.add(word)
                assert len(images)==len(ids)
                if observed:
                    assert pairs == rows[key]['pairs']
                    stats['lean_pairs'] += len(pairs)
                else:
                    stats['python_pairs'] += len(pairs)
                if count <= 240 and r.target.graph.nvertices <= 17:
                    assert images == inventory(r.target)
                    stats['target_inventories'] += 1


def exhaustive_small():
    """Enumerate all labeled targets through six vertices independently."""
    values = {}
    graphs = 0
    for n in range(7):
        pairs = tuple(combinations(range(n),2))
        rows = [(w.bit_count(),sum(1<<j for j,(a,b) in enumerate(pairs) if w>>a & w>>b & 1))
                for w in range(1<<n)]
        for g in range(1<<len(pairs)):
            hist = [0]*(n+1)
            for weight, selected in rows:
                if g & selected == 0:
                    hist[weight] += 1
            q = 0
            graphs += 1
            for h in reversed(hist):
                q += h
                values.setdefault(q,set()).add((n,g.bit_count()))
    for b in range(3):
        q = 15 << b
        for strict in (False,True):
            scores = {point for v, ps in values.items() if v%q==0 and (v>q if strict else v==q) for point in ps}
            minimal = {p for p in scores if not any(a<=p[0] and e<=p[1] and (a,e)!=p for a,e in scores)}
            assert minimal == {(l.n,len(l.edges)) for l in frontier.layouts(b,6,strict=strict)}
    return graphs


def main():
    memory = limit_memory(1450)
    stats = dict(counted_targets=0, lean_pairs=0, python_pairs=0, target_inventories=0)
    roots = tuple(dict.fromkeys(ROOT/'research'/name for name in (
        'ranked_choices','color_tables','tsp','long_walks','mixed_radix','set_matching',
        'clique_partitions',*LOCAL,'exact_cover_columns/formal',
    )))
    inputs = ('research/ranked_choices/fifteen_subset_frontier.py','research/ranked_choices/verify_subset_frontier.py')
    with checked_build(ROOT,modules=('SubsetEdgeFrontier',),inputs=inputs,receipts=(SMALL,),
                       local_roots=roots,namespace=NAMESPACE,generated=PROGRAM,
                       declarations=DECLARATIONS) as (replay,metadata):
        rows = replay(f'import {NAMESPACE}\nopen {NAMESPACE}',
                      [f'  probe {b} {cap}' for b,cap in PROFILES],2)
        fixtures = (*cases(),extra_case())
        for (b,cap), row in zip(PROFILES,rows,strict=True):
            relevant = [case for case in fixtures if case[2] == b]
            if not relevant:
                for contract in ('exact','strict_division'):
                    ls = frontier.layouts(b,cap,strict=contract=='strict_division')
                    assert {(l.n,l.threshold,l.factor,l.edges) for l in ls} == {
                        (r['target']['n'],r['target']['threshold'],r['factor'],
                         tuple(map(tuple,r['target']['edges']))) for r in row[contract]['independent-set']
                    }
            for source, _, _, _, unrank in relevant:
                check(source,b,cap,unrank,row,stats)
        for source, _, b, _, unrank in fixtures:
            if b in (2,128):
                check(source,b,59 if b==2 else 134,unrank,None,stats)
        stats['labeled_graphs_through_six'] = exhaustive_small()
        assert [(l.n,len(l.edges)) for l in frontier.layouts(2,17)] == [(7,3),(17,2)]
        assert [(l.n,len(l.edges)) for l in frontier.layouts(2,59)] == [(7,3),(17,2),(59,0)]
        assert [(l.n,len(l.edges),l.factor) for l in frontier.layouts(3,23,strict=True)] == [
            (9,3,2),(15,1,131),(23,0,69888),
        ]
    report = dict(successful=True, scope='Complete vertex/physical-edge Pareto frontier at every '
                  'specified vertex budget for Independent Set and Vertex Cover, on guarded '
                  'count-15*2^b sources. Each emitted point is nondominated among all target orders. '
                  'Exact counts and arbitrary strict integer divisors, with explicit witness maps.',
                  choice_ids=list(CHOICE_IDS), walk_ids=list(WALK_IDS), destinations=list(DESTINATIONS),
                  replay=stats, memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
