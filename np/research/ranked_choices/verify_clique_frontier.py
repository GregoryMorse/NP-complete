"""Replay compact Clique counts, witness maps, and physical size comparisons."""

import json
from itertools import combinations
from unittest.mock import patch

from np.classic import VertexSubset
from np.graphs import Graph
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.lean_checked_replay import checked_build

from . import fifteen_clique_frontier as frontier
from .verify_subset_frontier import RECEIPT as PREVIOUS
from .verify_subsets import CHOICE_IDS, LOCAL, ROOT, WALK_IDS, cases, extra_case, target_packet


NAMESPACE = 'AuditedCliqueFrontier'
RECEIPT = 'results/ranked-choice-fifteen-clique-frontier-lean.json'
DECLARATIONS = tuple('NPFormal.'+name for name in (
    'CliqueSupport.order_bound','CliqueSupport.arcCode','CliqueSupport.edges_same',
    'CliqueSupport.large_supported','CliqueSupport.largeCode','CliqueSupport.large_count',
    'CliqueLowThreshold.count_small','CliqueLowThreshold.count_decompose','CliqueLowThreshold.core_formula',
    'CliquePadding.edge_list','CliquePadding.edges_same','CliquePadding.largeCode','CliquePadding.count_formula',
    'CliqueCoreFrontier.least_fits','CliqueCoreFrontier.least_minimal','CliqueCoreFrontier.low_order',
    'CliqueCoreFrontier.low_count','CliqueCoreFrontier.low_edges','CliqueCoreFrontier.spanning',
    'CliqueCoreFrontier.reference_count','CliqueCoreFrontier.reference_order','CliqueCoreFrontier.finite_vertex_cutoff',
    'CliqueCoreFrontier.comparison_envelope',
    'CliqueIndexed.atomCode','CliqueIndexed.solutionSplit','CliqueIndexed.index',
    'CliqueIndexed.exact','CliqueIndexed.strict',
    'CliqueDegreeCounts.degree_sum','CliqueDegreeCounts.min_degree','CliqueDegreeCounts.arcSplit',
    'CliqueDegreeCounts.edges_detach','CliqueDegreeCounts.count_detach','CliqueDegreeCounts.count_with_lt',
    'CliqueDegreeCounts.detach_step','CliqueDegreeCounts.complete_neighbors',
    'CliqueCapacity.budget_after','CliqueCapacity.upper','CliqueCapacity.coordinates_valid',
    'CliqueCapacity.threshold_le_bound','CliqueCapacity.threshold_order',
    'CliqueColex.graph_order','CliqueColex.graph_edges','CliqueColex.graph_count','CliqueColex.padded_fit',
    'CliqueSetBounds.small_degree_or_clique','CliqueSetBounds.contains_lower',
    'CliqueSmallOptima.exact_fifteen','CliqueSmallOptima.strict_fifteen','CliqueSmallOptima.exact_thirty',
    'CliqueSmallOptima.sixty_at_seven','CliqueVerifiedLayouts.fifteen_parameters',
    'CliqueVerifiedLayouts.thirty_parameters','CliqueVerifiedLayouts.sixty_parameters',
    'CliqueVerifiedLayouts.fifteen_frontier_order','CliqueVerifiedLayouts.thirty_frontier_order',
    'CliqueVerifiedLayouts.sixty_exact_optimal_at_order','CliqueVerifiedLayouts.sixty_strict_optimal_at_order',
    'CliqueSixtyFrontier.exceptional_order','CliqueSixtyFrontier.exact_order','CliqueSixtyFrontier.strict_order',
    'CliqueSixtyFrontier.parameters','CliqueSixtyFrontier.decreasing','CliqueSixtyFrontier.dominates',
    'CliqueSixtyFrontier.optimal',
    'CliqueCompleteFrontier.bound_next','CliqueCompleteFrontier.bound_strict',
    'CliqueCompleteFrontier.sparse_separation','CliqueCompleteFrontier.sparse_parameters',
    'CliqueCompleteFrontier.sparse_optimal','CliqueCompleteFrontier.sparse_fits',
    'CliqueCompleteFrontier.sparse_suffix','CliqueCompleteFrontier.reference_parameters',
    'CliqueCompleteFrontier.parameters','CliqueCompleteFrontier.decreasing',
    'CliqueCompleteFrontier.lower_order','CliqueCompleteFrontier.order_rigidity',
    'CliqueCompleteFrontier.dominates','CliqueCompleteFrontier.optimal',
    'CliqueCompleteFrontier.complete_fifteen','CliqueCompleteFrontier.complete_one_twenty',
    'CliqueCompleteFrontier.one_twenty_size','CliqueCompleteFrontier.code',
    'CliqueCompleteFrontier.exact','CliqueCompleteFrontier.strict',
))
PROFILES = ((0,3,6),(0,14,6),(0,29,6),(0,29,12),(0,6,15),(1,29,6),(1,29,12),
            (1,6,15),(1,7,17),(1,59,17),(2,6,15),(2,7,17),(2,60,5),(2,59,17),
            (2,119,21),(3,119,21))
CAPACITY_PROFILES = ((0,15),(1,15),(3,15),(6,15),(7,30),(10,30),(11,45),(12,30),
                     (17,60),(20,120),(36,500),(65,17000),(400,1<<25))
STRICT_FIFTEEN = ((6,12),(8,11),(10,10),(11,9),(15,8),(17,7),(18,6),
                  (22,5),(24,4),(25,3),(27,2),(28,1),(29,0))
SIXTY_ORDERS = (59,58,57,55,54,52,48,47,45,41,33,32,30,26,18,17,15,7)
ONE_TWENTY_ORDERS = (119,118,117,115,114,112,108,107,105,101,93,92,90,86,78,62,61,59,55,47,31,7)

PROGRAM = '''
import CliqueSixtyFrontier
import CliqueCompleteFrontier
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace AuditedCliqueFrontier
open Lean NPFormal
open SubsetDuality (Instance problem)
open SubsetCountBounds (models)

def graph (n : Nat) (edges : List (Nat × Nat)) : SymmetricGraphs.Instance :=
  ⟨n,fun u v => edges.contains (min u.val v.val,max u.val v.val),fun u v => by
    rw [Nat.min_comm u.val v.val,Nat.max_comm u.val v.val]⟩

def graphData (p : Instance) : Json := Json.mkObj [
  ("n",toJson p.graph.n),("threshold",toJson p.bound),
  ("edges",toJson ((ThreeColorExtension.edges p.graph).map (fun (u,v) => [u.val,v.val])))]

def slices (p : Instance) : Json :=
  let core := CliqueSupport.output p
  let lifted := CliqueSupport.output (CliqueLowThreshold.high p)
  let big := if h : 2≤p.bound then
    let e := CliqueSupport.largeCode p h
    (SubsetCountBounds.enumeration .clique p).values.map fun a =>
      let out := e.encode a
      Json.arr #[toJson (List.ofFn a.val),toJson (List.ofFn out.val),toJson (List.ofFn (e.decode out).val)]
    else []
  Json.mkObj [("threshold",toJson p.bound),("raw",toJson (models .clique p)),
    ("core",graphData core),("nontrivial",toJson (models .clique lifted)),("pairs",toJson big)]

def raw (n : Nat) (edges : List (Nat × Nat)) : IO Unit := do
  let p : Instance := ⟨graph n edges,0⟩
  let data := (List.range (n+4)).map fun i : Nat => slices {p with bound := (i : Int)-2}
  IO.println (Json.arr data.toArray).compress

def packet (g : SymmetricGraphs.Instance) (free : Nat) (k : Int) : Json :=
  let p := CliquePadding.target g free k
  let q := models .clique ⟨g,max k 2⟩ + CliqueLowThreshold.smallMass (g.n+free) k
  let e := (CliqueIndexed.index g free k).trans (WitnessEquiv.finCast (CliquePadding.count_formula g free k))
  let ranks := if q≤240 then List.finRange q else
    [0,1,q/2,q-2,q-1].filterMap fun j => if h : j<q then some ⟨j,h⟩ else none
  let pairs := ranks.map fun i =>
    let w := e.decode i
    Json.arr #[toJson i.val,toJson (List.ofFn w.val),toJson (e.encode w).val]
  Json.mkObj [("target",graphData p),("count",toJson q),("pairs",toJson pairs)]

def padded (n free : Nat) (edges : List (Nat × Nat)) (k : Int) : IO Unit := do
  IO.println (packet (graph n edges) free k).compress

def rounding (b n : Nat) (edges : List (Nat × Nat)) : IO Unit := do
  let g := graph n edges
  let q := RankedFifteenBounds.amount b
  let outputs := [false,true].map fun z =>
    let dest := CliqueCoreFrontier.low q g z true
    Json.mkObj [("factor",toJson (CliqueCoreFrontier.useDivisor q g z true)),
      ("target",Json.mkObj [("n",toJson dest.graph.n),("threshold",toJson dest.bound),
        ("edges",toJson (edges.map (fun (u,v) => [u,v])))])]
  IO.println (Json.arr outputs.toArray).compress

def named : IO Unit := do
  let pureTargets := (List.finRange 7).map (fun i => graphData (CliqueVerifiedLayouts.fifteen i))
  let thirty := (List.finRange 13).map (fun i => graphData (CliqueVerifiedLayouts.thirty i))
  let sixty := (List.finRange 18).map (fun i => graphData (CliqueSixtyFrontier.target i))
  IO.println (Json.mkObj [("fifteen",Json.arr pureTargets.toArray),("thirty",Json.arr thirty.toArray),
    ("sixty",Json.arr sixty.toArray)]).compress

def completePoint (b : Nat) (strict : Bool) (m : Nat) : IO Unit := do
  let e := CliqueCompleteFrontier.code b strict m
  let g := CliqueCompleteFrontier.target b strict m
  let pairs := (List.finRange (RankedFifteenBounds.amount (SubsetEdgeFrontier.exp b strict))).map fun i =>
    let word := e.encode i
    Json.arr #[toJson i.val,toJson (List.ofFn word.val),toJson (e.decode word).val]
  IO.println (Json.mkObj [("target",graphData g),("pairs",Json.arr pairs.toArray)]).compress

def capacityProbe (m required : Nat) : IO Unit := do
  let (a,r) := CliqueCapacity.coordinates m
  let cap := CliqueCapacity.capacity a r
  let core := CliqueColex.graph a r
  let dest := CliqueColex.padded a r (required-cap-1)
  let fits := decide (core.n+cap+1≤required)
  IO.println (Json.mkObj [("a",toJson a),("r",toJson r),("capacity",toJson cap),
    ("core",graphData ⟨core,2⟩),("fits",toJson fits),("padded_order",toJson dest.graph.n)]).compress

end AuditedCliqueFrontier
'''


def _support(graph):
    support = sorted({v for edge in graph.edges for v in edge})
    locations = {v:i for i,v in enumerate(support)}
    return support,tuple((locations[u],locations[v]) for u,v in graph.edges)


def _oracle(target):
    """Use a separate inventory on the core and add the permitted atoms."""
    graph, k = target.graph,target.threshold
    support, edges = _support(graph)
    if k<=0:
        yield (False,)*graph.nvertices
    if k<=1:
        yield from (tuple(j==i for j in range(graph.nvertices)) for i in range(graph.nvertices))
    for word in sorted(oracle_core(len(support),edges,max(2,k)),key=_mask):
        used = {vertex for vertex,on in zip(support,word,strict=True) if on}
        yield tuple(j in used for j in range(graph.nvertices))


def _mask(word):
    return sum(1 << i for i,take in enumerate(word) if take)


def oracle_core(n, edges, threshold):
    graph = VertexSubset(Graph(n,edges,False),threshold,'clique')
    return {tuple(bool(i>>j & 1) for j in range(n)) for i in range(1<<n)
            if graph.accepts(tuple(bool(i>>j & 1) for j in range(n)))}


def raw_cases():
    for n in range(5):
        edges = tuple(combinations(range(n),2))
        for m in set((0,1,min(3,len(edges)),len(edges))):
            yield from ((n,es) for es in combinations(edges,m))
    yield 5,((0,2),(0,4),(2,4))
    yield 6,((1,2),(1,5),(2,5),(3,4))


def check_raw(n, edges, packets):
    g = Graph(n,edges,False)
    support, effective = _support(g)
    pairs = 0
    for k,row in zip(range(-2,n+2),packets,strict=True):
        actual = oracle_core(n,edges,k)
        high = oracle_core(len(support),effective,max(2,k))
        assert row['raw'] == len(actual) and row['nontrivial'] == len(high)
        assert row['core'] == target_packet(VertexSubset(Graph(len(support),effective,False),k,'clique'))
        assert len(actual) == len(high)+(n+(k<=0) if k<=1 else 0)
        if k>=2:
            forward = set()
            for full, core, back in row['pairs']:
                assert full==back and tuple(core)==tuple(full[i] for i in support)
                forward.add(tuple(core))
            assert forward==high
            pairs += len(forward)
    return pairs


def exhaustive_small():
    """Verify the bounded frontier against every labeled graph through order six."""
    feasible = {(b,s):set() for b in range(3) for s in (False,True)}
    capacities = [frontier._capacity(*frontier._coordinates(m)) for m in range(16)]
    graphs = 0
    for n in range(7):
        pairs = tuple(combinations(range(n),2))
        signatures = [(s.bit_count(),sum(1<<j for j,(u,v) in enumerate(pairs) if s>>u & s>>v & 1))
                      for s in range(1<<n)]
        for mask in range(1<<len(pairs)):
            m = mask.bit_count()
            hist = [0]*(n+1)
            for k,edges in signatures:
                if mask&edges==edges:
                    hist[k] += 1
            graphs += 1
            assert sum(hist[2:])<=capacities[m]
            count = 0
            for mass in reversed(hist):
                count += mass
                for b,s in feasible:
                    q = 15<<b
                    if count%q==0 and (count>q if s else count==q):
                        feasible[b,s].add((n,m))
    for (b,s),points in feasible.items():
        for cap, edge_cap in ((4,6),(5,5),(5,10),(6,6),(6,12),(6,15)):
            fit = {(n,m) for n,m in points if n<=cap and m<=edge_cap}
            wanted = {p for p in fit if not any(a<=p[0] and e<=p[1] and (a,e)!=p for a,e in fit)}
            got = {(l.target.graph.nvertices,len(l.target.graph.edges))
                   for l in frontier.layouts(b,cap,edge_cap,strict=s)}
            assert wanted==got
    return graphs


def target_cases():
    examples = set()
    for b,n,m in PROFILES:
        for s in (False,True):
            for l in frontier.layouts(b,n,m,strict=s):
                if not l.reference:
                    g = l.target.graph
                    support, edges = _support(g)
                    examples.add((len(support),g.nvertices-len(support),edges,l.target.threshold))
    examples.update(((0,0,(),0),(0,4,(),1),(0,4,(),2),(0,4,(),-1),
                     (3,3,((0,1),(0,2),(1,2)),2),(3,3,((0,1),(0,2),(1,2)),3),
                     (3,3,((0,1),(0,2),(1,2)),4),(0,255,(),1)))
    return sorted(examples)


def check_code(core,free,edges,k,row):
    target = VertexSubset(Graph(core+free,edges,False),k,'clique')
    assert target_packet(target)==row['target']
    if row['count']<=240:
        actual = list(_oracle(target))
        assert len(actual)==row['count']
        assert row['pairs']==[[i,list(w),i] for i,w in enumerate(actual)]
    unrank,rank = frontier._codec(target)
    for i,word,back in row['pairs']:
        w = tuple(word)
        assert i==back and w==unrank(i) and rank(w)==i and target.accepts(w)
    return len(row['pairs'])


def check_reductions():
    stats = dict(counted_targets=0, source_target_pairs=0)
    for source,_,b,source_words,unrank in (*cases(),extra_case()):
        if b not in (0,1,2,3) or source_words is None:
            continue
        count = 15<<b
        assert len(source_words)==count and {unrank(i) for i in range(count)}==source_words
        profiles = tuple((n,m) for z,n,m in PROFILES if z==b)
        for n,m in profiles:
            for contract in ('exact','strict_division'):
                for r in frontier.build(source,max_vertices=n,max_edges=m,contract=contract):
                    d = count_factor(r)
                    actual = set(_oracle(r.target))
                    assert recover_count(r,len(actual))==count
                    assert d>1 if contract=='strict_division' else d==1
                    images = set()
                    for i in range(count):
                        w = unrank(i)
                        for tag in range(d):
                            image = encode_with_tag(r,w,tag)
                            assert decode_with_tag(r,image)==(w,tag)
                            images.add(image)
                    assert images==actual
                    stats['counted_targets'] += 1
                    stats['source_target_pairs'] += len(actual)
    return stats


def check_no_search():
    with patch.object(frontier,'_cores',side_effect=AssertionError('a settled budget used core enumeration')):
        assert len(frontier.layouts(0,14,6))==7
        assert len(frontier.layouts(0,29,12,strict=True))==13
        assert len(frontier.layouts(1,29,12))==13
        assert not frontier.layouts(2,7,16)
        assert not frontier.layouts(1,7,16,strict=True)
        assert len(frontier.layouts(2,7,17))==1
        assert len(frontier.layouts(1,7,17,strict=True))==1
        assert not frontier.layouts(128,134,40)
        large = frontier.layouts(6,800,40)
        assert large
        for point in large:
            target = point.target
            support, edges = _support(target.graph)
            actual = sum(frontier._histogram(frontier._adjacency(len(support),edges)))
            assert target.threshold==0 and point.factor==1 and target.graph.nvertices+1+actual==960
    _, unresolved = frontier._colex_representatives(60,1,8,16,7)
    assert unresolved=={15,16}
    return 9


def check_budgets(orders,exponent):
    """Cover both sides of every feasible vertex and edge boundary."""
    profiles = 0
    with patch.object(frontier,'_cores',side_effect=AssertionError('a settled budget used core enumeration')):
        for b,strict in ((exponent,False),(exponent-1,True)):
            for vertices in range(orders[0]+2):
                for edges in range(len(orders)+2):
                    actual = frontier.layouts(b,vertices,edges,strict=strict)
                    expected = [(n,m) for m,n in reversed(tuple(enumerate(orders)))
                                if n<=vertices and m<=edges]
                    assert [(p.target.graph.nvertices,len(p.target.graph.edges)) for p in actual]==expected
                    assert all(p.factor==1+strict for p in actual)
                    profiles += 1
    return profiles


def check_sparse_search():
    """The sparse branch can reject huge budgets before computing any binomial tails."""
    with patch.object(frontier.fifteen_subset,'_boundary',side_effect=AssertionError('unexpected tail scan')), \
            patch.object(frontier,'_cores',side_effect=AssertionError('unexpected core search')), \
            patch.object(frontier,'_capacity',wraps=frontier._capacity) as capacity:
        e = 4096
        last = (e+4)*(e+3)//2-1
        assert not frontier.layouts(e,e+5,last)
        assert 0<capacity.call_count<=(last+1).bit_length()
        return capacity.call_count


def check_complete(replay,prelude):
    """Compare every rank in both count-120 modes with the formal target and inverse."""
    pairs = 0
    for b,strict in ((3,False),(2,True)):
        points = frontier.layouts(b,119,21,strict=strict)
        calls = [f'  completePoint {b} {str(strict).lower()} {m}' for m in range(22)]
        for point,row in zip(reversed(points),replay(prelude,calls,6),strict=True):
            assert row['target']==target_packet(point.target)
            assert point.factor==1+strict
            if point.reference:
                unrank,rank = frontier.fifteen_subset._threshold_codec(7,2)
            else:
                unrank,rank = frontier._codec(point.target)
            actual = set(_oracle(point.target))
            assert len(actual)==len(row['pairs'])==120
            for index,(i,word,back) in enumerate(row['pairs']):
                w = tuple(word)
                assert i==index==back==rank(w) and w==unrank(i)
                actual.remove(w)
                pairs += 1
            assert not actual
    return pairs


def check_named(row):
    exact = frontier.layouts(0,14,6)
    strict = frontier.layouts(0,29,12,strict=True)
    pure_thirty = frontier.layouts(1,29,12)
    sixty = frontier.layouts(2,59,17)
    strict_sixty = frontier.layouts(1,59,17,strict=True)
    assert [target_packet(x.target) for x in reversed(exact)]==row['fifteen']
    assert [target_packet(x.target) for x in reversed(strict)]==row['thirty']
    assert [target_packet(x.target) for x in reversed(pure_thirty)]==row['thirty']
    assert [target_packet(x.target) for x in reversed(sixty)]==row['sixty']
    assert [target_packet(x.target) for x in reversed(strict_sixty)]==row['sixty']
    assert all(x.factor==2 for x in (*strict,*strict_sixty))
    assert all(x.factor==1 for x in (*exact,*pure_thirty,*sixty))
    return len(exact)+len(strict)+len(pure_thirty)+len(sixty)+len(strict_sixty)


def check_capacity(m,required,row):
    a,r = frontier._coordinates(m)
    assert (row['a'],row['r'])==(a,r) and 0<=r<a and m==a*(a-1)//2+r
    core_order = a+bool(r)
    core_edges = frontier._colex_core(a,r)
    graph = VertexSubset(Graph(core_order,core_edges,False),2,'clique')
    assert row['core']==target_packet(graph)
    maximum = frontier._capacity(a,r)
    assert row['capacity']==maximum
    expected_order = max(core_order,required-maximum-1)
    assert row['padded_order']==expected_order
    assert row['fits']==(required>=core_order+maximum+1)


def main():
    memory = limit_memory(1450)
    roots = tuple(dict.fromkeys(ROOT/'research'/name for name in (
        'ranked_choices','color_tables','tsp','long_walks','mixed_radix','set_matching',
        'clique_partitions',*LOCAL,'exact_cover_columns/formal',
    )))
    inputs = ('research/ranked_choices/fifteen_clique_frontier.py','research/ranked_choices/verify_clique_frontier.py')
    with checked_build(ROOT,modules=('CliqueSixtyFrontier','CliqueCompleteFrontier'),inputs=inputs,receipts=(PREVIOUS,),
                       local_roots=roots,namespace=NAMESPACE,generated=PROGRAM,
                       declarations=DECLARATIONS) as (replay,metadata):
        prelude = f'import {NAMESPACE}\nopen {NAMESPACE}'
        raw = sorted(set(raw_cases()))
        rows = replay(prelude,[f'  raw {n} {list(es)}' for n,es in raw],12)
        support_pairs = sum(check_raw(n,es,row) for (n,es),row in zip(raw,rows,strict=True))
        padded = target_cases()
        rows = replay(prelude,[f'  padded {n} {f} {list(es)} ({k})' for n,f,es,k in padded],8)
        target_pairs = sum(check_code(*p,row) for p,row in zip(padded,rows,strict=True))
        complete = tuple(combinations(range(5),2))
        rounding = ((0,0,()),(0,5,complete),(0,6,(*complete,(0,5),(1,5))),
                    (1,5,complete),(2,5,complete),(12,0,()))
        rows = replay(prelude,[f'  rounding {b} {n} {list(es)}' for b,n,es in rounding],6)
        for (b,n,es),row in zip(rounding,rows,strict=True):
            hist = frontier._histogram(frontier._adjacency(n,es))
            q = 15<<b
            for k,rec in zip((1,0),row,strict=True):
                cost = sum(hist)+1-k
                d = max(2,(n+cost+q-1)//q)
                assert rec==dict(factor=d,target=dict(n=q*d-cost,threshold=k,edges=list(map(list,es))))
        stats = check_reductions()
        stats.update(labeled_graphs_through_six=exhaustive_small(),raw_profiles=len(raw),
                     padded_profiles=len(padded),support_pairs=support_pairs,lean_pairs=target_pairs)
        stats['no_search_profiles'] = check_no_search()
        stats['sixty_budget_profiles'] = check_budgets(SIXTY_ORDERS,2)
        stats['one_twenty_budget_profiles'] = check_budgets(ONE_TWENTY_ORDERS,3)
        stats['one_twenty_lean_pairs'] = check_complete(replay,prelude)
        stats['large_sparse_probes'] = check_sparse_search()
        stats['named_optimal_targets'] = check_named(replay(prelude,['  named'],1)[0])
        rows = replay(prelude,[f'  capacityProbe {m} {r}' for m,r in CAPACITY_PROFILES],8)
        for (m,r),row in zip(CAPACITY_PROFILES,rows,strict=True):
            check_capacity(m,r,row)
        stats['capacity_profiles'] = len(rows)
        q15 = [(l.target.graph.nvertices,len(l.target.graph.edges)) for l in frontier.layouts(0,14,6)]
        assert q15==[(4,6),(7,5),(9,4),(10,3),(12,2),(13,1),(14,0)]
        strict15 = tuple((l.target.graph.nvertices,len(l.target.graph.edges))
                         for l in frontier.layouts(0,29,12,strict=True))
        assert strict15==STRICT_FIFTEEN
    report = dict(successful=True, scope='Physical Clique vertex/edge comparisons using edge-endpoint '
                  'cores, optimal low-threshold padding for each core, all admissible integer '
                  'divisors, and typed exact and strict witness maps. The degree recurrence proves '
                  'the closed colex maximum and its attainment, the complete fronts at count 15 '
                  'and exact count 30. The verified eighteen-point count-60 frontier is complete '
                  'over all Clique graphs and signed thresholds for exact count 60 and strict '
                  'multiples of 30. The general sparse prefix is optimal at every exponent. '
                  'When a complete graph realizes the boundary count, this prefix plus the '
                  'complete graph gives the whole frontier, including all 22 size points for '
                  'exact count 120 and strict multiples of 60. The '
                  'Python compiler bypasses enumeration where the closed bound settles a layout.',
                  choice_ids=list(CHOICE_IDS),walk_ids=list(WALK_IDS),destinations=['clique'],
                  exact_count_15_frontier=q15,strict_count_15_frontier=strict15,
                  count_60_frontier=list(reversed(tuple((n,m) for m,n in enumerate(SIXTY_ORDERS)))),
                  count_120_frontier=[(n,m) for m,n in reversed(tuple(enumerate(ONE_TWENTY_ORDERS)))],
                  replay=stats,memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
