"""Replay the SAT, 3SAT and ILP frontiers on ranked choice families."""

import json
from dataclasses import replace
from itertools import combinations, product

from np.classic import BinaryILP, ExactCover, VertexSubset
from np.families.set_matching import SetPacking, ThreeMatching
from np.graphs import Graph
from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.lean_checked_replay import checked_build

from . import fifteen
from ..long_walks import complete_rank, ranked_fifteen
from ..long_walks.verify_complete_rank import LOCAL, ROOT
from ..long_walks.verify_fifteen_frontier import RECEIPT as CNF
from ..long_walks.verify_fifteen_frontier import SOURCE_IDS as WALK_IDS
from ..long_walks.verify_fifteen_frontier import fixtures as walk_fixtures


HERE = ROOT/'research/ranked_choices'
RECEIPT = 'results/ranked-choice-fifteen-lean.json'
NAMESPACE = 'AuditedRankedChoiceFifteen'
CHOICE_IDS = ('vertex-cover','independent-set','clique','set-packing','3-dimensional-matching','exact-cover')
DESTINATIONS = ('sat','3sat','binary-ilp')
DECLARATIONS = tuple('NPFormal.'+name for name in (
    'BlockRanks.live', 'BlockRanks.laminar', 'BlockRanks.certificate', 'BlockRanks.onePerBlock',
    'BlockRanks.count_product', 'BlockRanks.rank', 'FifteenChoiceRoutes.cluster_word',
    'FifteenChoiceRoutes.certify', 'FifteenChoiceRoutes.clusterRank', 'FifteenChoiceRoutes.subsetView',
    'FifteenChoiceRoutes.packingView', 'FifteenChoiceRoutes.matchingView', 'FifteenChoiceRoutes.certifyCover',
    'FifteenChoiceRoutes.coverRank', 'FifteenChoiceRoutes.exact', 'FifteenChoiceRoutes.strict',
    'FifteenChoiceRoutes.decision', 'FifteenChoiceRoutes.exactCover', 'FifteenChoiceRoutes.strictCover',
    'FifteenChoiceRoutes.decisionCover', 'RankedFifteenILP.split_twos', 'RankedFifteenILP.ilp_layout',
    'RankedFifteenILP.exact_vector', 'RankedFifteenILP.strict_vector', 'RankedFifteenILP.exact_minimum',
    'RankedFifteenILP.strict_minimum', 'RankedFifteenILP.exact', 'RankedFifteenILP.strict',
    'RankedFifteenILP.decision', 'RankedILPInterval.emitted_count', 'RankedILPInterval.recover_count',
    'ILPCosts.true_minimum',
))


def clusters(sizes):
    labels = [i for j in range(max(sizes)) for i, size in enumerate(sizes) if j < size]
    groups, n = len(sizes), len(labels)
    inside = tuple((u, v) for u, v in combinations(range(n), 2) if labels[u] == labels[v])
    outside = tuple((u, v) for u, v in combinations(range(n), 2) if labels[u] != labels[v])
    g = Graph(n, inside, False)
    yield VertexSubset(g, n-groups, 'vertex-cover'), labels
    yield VertexSubset(g, groups, 'independent-set'), labels
    yield VertexSubset(Graph(n, outside, False), groups, 'clique'), labels
    yield SetPacking(groups, tuple((i,) for i in labels), groups), labels
    yield ThreeMatching((groups,n,n), tuple((i,j,n-j-1) for j,i in enumerate(labels)), groups), labels


def cover(exponent):
    if exponent == 0:
        return ExactCover(2, ((1,), (0,), (1,), (1,), (0,), (1,), (0,), (1,)))
    rows = ((2,), (0,1), (2,), (1,), (2,), (0,1), (2,), (0,1), (2,))
    return ExactCover(3, rows+((),)*exponent)


def choice_fixtures():
    for sizes, b, full in (((3,5),0,True), ((5,1,2,3,2),2,True), ((3,5)+(2,)*12,12,False)):
        for source, labels in clusters(sizes):
            yield source, labels, b, full
    for b in (0,2,128):
        yield cover(b), [], b, b < 128


def lean_call(p, labels, b, full):
    call = '  FifteenChoiceProbes.'
    finish = f'{b} {str(full).lower()}'
    if isinstance(p, ExactCover):
        return call+f'cover {p.universe} {list(map(list,p.sets))} {finish}'
    groups = len(set(labels))
    guard = f'{groups} {labels} {finish}'
    if isinstance(p, VertexSubset):
        kind = {'vertex-cover': 'cover', 'independent-set': 'independent', 'clique': 'clique'}[p.kind]
        return call+f'subset .{kind} {p.graph.nvertices} {list(p.graph.edges)} ({p.threshold}) {guard}'
    if isinstance(p, SetPacking):
        return call+f'packing {p.universe} {list(map(list,p.sets))} ({p.threshold}) {guard}'
    if isinstance(p, ThreeMatching):
        x,y,z = p.part_sizes
        return call+f'matching {x} {y} {z} {list(p.triples)} ({p.threshold}) {guard}'
    raise TypeError(type(p))


def source_data(p):
    if isinstance(p, VertexSubset):
        return dict(n=p.graph.nvertices, bound=p.threshold, edges=list(map(list,p.graph.edges)))
    if isinstance(p, ExactCover):
        return dict(universe=p.universe, sets=list(map(list,p.sets)))
    if isinstance(p, SetPacking):
        return dict(universe=p.universe, bound=p.threshold, sets=list(map(list,p.sets)))
    if isinstance(p, ThreeMatching):
        return dict(parts=list(p.part_sizes), bound=p.threshold, triples=list(map(list,p.triples)))
    raise TypeError(type(p))


def target_data(target):
    if isinstance(target, BinaryILP):
        return dict(n=target.nvars, matrix=list(map(list,target.matrix)), rhs=list(target.rhs),
                    bits=[target.coefficient_bits,target.rhs_bits])
    return dict(n=target.nvars, clauses=list(map(list,target.clauses)))


def vector(target):
    keys = ('n','m','nnz','b_A','b_rhs','integer_payload_bits') if isinstance(target,BinaryILP) else ('n','m','L','k')
    return tuple(target.parameters[k] for k in keys)


def expected_vector(destination,b,f):
    bit = f-1
    if destination == 'binary-ilp':
        return (b+4+bit,1,4,1,1,b+5+bit)
    return (b+4+bit,1,4,4) if destination=='sat' else (b+5+bit,3,6,2)


def check_contracts(p, source_id, destination, observed, b, words, inventory, stats, build):
    decision = build(contract='decision')
    assert decision.source_id == source_id and decision.target_id == destination
    assert decision.counting == 'decision_only' and observed['decision'] == target_data(decision.target)
    assert tuple(oracle_models(decision.target)) == ((),) and p.accepts(decision.decode(()))
    assert decision.encode(words[0]) == ()
    for key, contract, factor in (('exact','exact',1),('strict','strict_division',2)):
        r = build(contract=contract)
        assert r.source == p and r.source_id == source_id and r.target_id == destination
        assert r.predicted_size == r.target.size and count_factor(r) == factor
        assert observed[key]['target'] == target_data(r.target)
        assert vector(r.target) == expected_vector(destination,b,factor)
        if factor==2:
            assert observed[key]['factor']==2
        expected = []
        images = set()
        for w in words:
            for tag in range(factor):
                image = encode_with_tag(r,w,tag)
                assert decode_with_tag(r,image)==(w,tag)
                expected.append([list(w),list(image),list(w)] if factor==1 else
                                [list(w),tag,list(image),list(w),tag])
                images.add(image)
        assert observed[key]['pairs']==expected and len(images)==len(words)*factor
        stats['lean_pairs'] += len(expected)
        if inventory is not None:
            actual = set(oracle_models(r.target))
            assert actual == images and recover_count(r,len(actual))==len(inventory)
            assert len(actual)==len(inventory)*factor
            if factor==2:
                assert len(actual)>len(inventory)
            stats['target_inventories'] += 1
        else:
            stats['large_tapes'] += 1


def check_choice(case, row, stats):
    p, labels, b, full = case
    assert row['source'] == source_data(p) and row['exponent']==b
    source_id, plan, negate = fifteen.analyze(p)
    q=15 << b
    assert plan.count==q
    if labels:
        assert plan.blocks == tuple(tuple(z for z,g in enumerate(labels) if g==i) for i in sorted(set(labels)))
    ids = range(q) if full else (0,1,2,q//2,q-2,q-1)
    choices = [plan.unrank(i) for i in ids]
    assert all(plan.rank(w)==i for i,w in zip(ids,choices,strict=True))
    words = [tuple(not bit for bit in w) for w in choices] if negate else choices
    assert all(p.accepts(w) for w in words)
    inventory = {w for w in product((False,True),repeat=plan.rows) if p.accepts(w)} if full else None
    if inventory is not None:
        assert set(words)==inventory and len(inventory)==q
    for destination in DESTINATIONS:
        check_contracts(p,source_id,destination,row[destination],b,words,inventory,stats,
                        lambda **opts: fifteen.build(p,destination=destination,**opts))


def check_walk(fixture, row, stats):
    _,p,source_id = fixture
    _,walk = ranked_fifteen._walk_view(p)
    words = [complete_rank._unrank(walk,i) for i in range(60)]
    inventory = set(oracle_models(p))
    assert set(words)==inventory and len(inventory)==60
    check_contracts(p,source_id,'binary-ilp',row,2,words,inventory,stats,lambda **opts: fifteen.walk_ilp(p,**opts))


def refusals():
    subset, labels = list(clusters((3,5)))[1]
    for bound in (1,3):
        yield replace(subset,threshold=bound),labels,0,False
    yield VertexSubset(Graph(3,((0,1),(1,2)),False),1,'independent-set'),[0,0,0],0,False
    yield ExactCover(2,((0,),(1,),(0,1))),[],0,False
    yield ExactCover(2,((0,),)),[],0,False
    yield ExactCover(3,((0,2),(1,2))),[],0,False
    yield ExactCover(1,((0,),)*4),[],0,False


def main():
    memory = limit_memory(1450)
    inputs = ('research/ranked_choices/fifteen.py','research/ranked_choices/verify_fifteen.py',
              'encodings/rank_encodings.py','research/exact_cover_columns/laminar_rank.py')
    parents=(CNF,'results/exact-cover-laminar-source-lean.json','results/matching-ilp-lean.json',
             'results/exact-cover-ranked-ilp-lean.json')
    program=f'import FifteenChoiceProbes\nnamespace {NAMESPACE}\nend {NAMESPACE}\n'
    prefix=f'import {NAMESPACE}\nopen NPFormal'
    cases = list(choice_fixtures())
    walks = list(walk_fixtures())
    rejected = list(refusals())
    stats=dict(lean_pairs=0,target_inventories=0,large_tapes=0)
    with checked_build(ROOT,modules=('FifteenChoiceProbes',),inputs=inputs,receipts=parents,
                       local_roots=(HERE,ROOT/'research/long_walks',ROOT/'research/mixed_radix',ROOT/'research/set_matching',
                                    *(ROOT/'research'/p for p in (*LOCAL,'exact_cover_columns/formal'))),
                       namespace=NAMESPACE,generated=program,declarations=DECLARATIONS) as (replay, metadata):
        for case,row in zip(cases,replay(prefix,[lean_call(*c) for c in cases],3),strict=True):
            check_choice(case,row,stats)
        calls=['  FifteenChoiceProbes.'+call for call,_,_ in walks]
        for fixture,row in zip(walks,replay(prefix,calls,3),strict=True):
            check_walk(fixture,row,stats)
        for case,row in zip(rejected,replay(prefix,[lean_call(*c) for c in rejected],4),strict=True):
            assert row=={'rejected': True}
            try:
                fifteen.build(case[0])
            except ValueError:
                pass
            else:
                raise AssertionError('Python accepted a rejected ranked-choice profile')
    report=dict(successful=True, scope='For count 15*2^b, verified rank adapters for tight cluster '
                'threshold sources and satisfiable laminar Exact Cover. Exact and strict SAT and 3SAT '
                'frontiers and simultaneous signed binary ILP minima. The guarded count-60 walks, '
                'Hamiltonian paths/cycles and TSP share the ILP target.',
                choice_ids=list(CHOICE_IDS),walk_ids=list(WALK_IDS),destinations=list(DESTINATIONS),
                choice_profiles=len(cases),walk_profiles=len(walks),rejected_profiles=len(rejected),replay=stats,
                memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
