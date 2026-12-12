"""Replay the three ranked graph-subset targets and minimum-order bounds."""

import json
from functools import cache
from itertools import combinations, product
from math import comb

from np.classic import VertexSubset
from np.graphs import Graph
from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.lean_checked_replay import checked_build

from . import fifteen, fifteen_subset
from .verify_fifteen import cover, refusals
from .verify_numeric import CHOICE_IDS, LOCAL, ROOT, WALK_IDS, RECEIPT as NUMERIC, cases


RECEIPT = 'results/ranked-choice-fifteen-subsets-lean.json'
NAMESPACE = 'AuditedRankedChoiceSubsets'
DESTINATIONS = ('independent-set', 'vertex-cover', 'clique')
LAYOUTS = ('order', 'inactive')
DECLARATIONS = tuple('NPFormal.' + name for name in (
    'BitThresholdRank.card_head', 'BitThresholdRank.rank', 'BitThresholdRank.tail_count',
    'SubsetCountBounds.conflict_density', 'SubsetCountBounds.order_floor', 'SubsetCountBounds.thin_boundary',
    'SubsetCountBounds.boundary_semantics', 'SubsetCountBounds.inactive_count',
    'SubsetCountBounds.inactive_exact', 'SubsetCountBounds.inactive_strict',
    'RankedFifteenSubset.independent_split', 'RankedFifteenSubset.core_count',
    'RankedFifteenSubset.independentRank', 'RankedFifteenSubset.code', 'RankedFifteenSubset.target_count',
    'RankedFifteenSubset.graph_edges', 'RankedFifteenSubset.target_vector',
    'RankedFifteenSubset.target_conflicts', 'RankedFifteenSubset.target_inactive',
    'RankedFifteenSubset.exact', 'RankedFifteenSubset.strict', 'RankedFifteenSubset.decision',
    'RankedFifteenSubset.decision_vector', 'RankedSubsetOrder.empty_count',
    'RankedSubsetOrder.smallCode', 'RankedSubsetOrder.code', 'RankedSubsetOrder.count_target',
    'RankedSubsetOrder.exact_order_minimum', 'RankedSubsetOrder.strict_order_minimum',
    'RankedSubsetOrder.exact', 'RankedSubsetOrder.strict',
    'PinnedThresholdCounts.pinned_count', 'SparseThresholdCounts.pair_count',
    'SparseThresholdCounts.joint_count', 'SparseThresholdCounts.joined_length',
    'SparseThresholdCounts.one_edge', 'SparseThresholdCounts.two_edges',
    'SparseThresholdCounts.sparse_spectrum', 'SparseThresholdCounts.comparison_envelope',
))


@cache
def inventory(target):
    return set(oracle_models(target))


def extra_case():
    source = cover(3)
    source_id, plan, negate = fifteen.analyze(source)
    assert not negate and plan.count == 120
    words = {w for w in product((False, True), repeat=plan.rows) if source.accepts(w)}
    return source, source_id, 3, words, plan.unrank


def target_packet(target):
    return dict(n=target.graph.nvertices, threshold=target.threshold, edges=list(map(list, target.graph.edges)))


@cache
def expected_size(kind, layout, exponent):
    n = exponent + 4
    selected = None
    if layout == 'order':
        selected = next((
            k for k in range(n+1) if sum(comb(n,j) for j in range(k,n+1)) == 15 << exponent
        ), None)
    if selected is None:
        n += 1
        conflicts, k = 3, 0
    else:
        conflicts, k = 0, selected
    return n, comb(n,2)-conflicts if kind == 'clique' else conflicts, n-k if kind == 'vertex-cover' else k


def check(source, source_id, b, source_words, unrank, row, stats):
    q = 15 << b
    ranks = range(q) if source_words is not None else (0, 1, 2, q//2, q-2, q-1)
    by_rank = {i: unrank(i) for i in ranks}
    if source_words is not None:
        assert len(source_words) == q and set(by_rank.values()) == source_words
    for kind in DESTINATIONS:
        for layout in LAYOUTS:
            data = row[kind][layout] if row is not None else None
            d = fifteen_subset.build(source, kind=kind, layout=layout, contract='decision')
            assert d.counting == 'decision_only' and inventory(d.target) == {()}
            assert d.encode(unrank(0)) == () and d.decode(()) == unrank(0)
            assert target_packet(d.target) == {'n': 0, 'edges': [], 'threshold': 0}
            if data is not None:
                assert target_packet(d.target) == data['decision']
            for key, contract, factor in (('exact', 'exact', 1), ('strict', 'strict_division', 2)):
                r = fifteen_subset.build(source, kind=kind, layout=layout, contract=contract)
                assert (r.source, r.source_id, r.target_id) == (source, source_id, kind)
                assert r.counting == ('bijective' if factor == 1 else 'constant_factor')
                assert r.predicted_size == r.target.size and count_factor(r) == factor
                g = r.target.graph
                assert (g.nvertices, len(g.edges), r.target.threshold) == expected_size(kind, layout, b+factor-1)
                if data is not None:
                    observed = data[key]
                    assert observed['target'] == target_packet(r.target) and observed.get('factor',1) == factor
                images = set()
                pairs = []
                for i, w in by_rank.items():
                    for tag in range(factor):
                        image = encode_with_tag(r,w,tag)
                        assert r.target.accepts(image) and decode_with_tag(r,image)==(w,tag)
                        images.add(image)
                        if factor == 1:
                            pairs.append([i,list(image),i])
                        else:
                            pairs.append([i,tag,list(image),i,tag])
                assert len(images) == len(by_rank)*factor
                if data is not None:
                    assert pairs == observed['pairs']
                    stats['lean_pairs'] += len(pairs)
                if source_words is not None:
                    actual = inventory(r.target)
                    assert actual == images and recover_count(r,len(actual))==q
                    if factor == 2:
                        assert len(actual)>q
                    stats['target_inventories'] += 1
                else:
                    stats['lean_large_tapes' if data is not None else 'python_large_tapes'] += 1


def sparse_fixtures():
    for n in range(5):
        complete = tuple(combinations(range(n),2))
        for size in range(3):
            yield from ((n,es) for es in combinations(complete,size))
    for es in ((),((0,5),),((0,5),(2,5)),((0,5),(2,3))):
        yield 6,es


def check_spectrum(n, edges, row):
    assert row['n'] == n and row['edges'] == list(map(list,edges))
    missing = tuple(e for e in combinations(range(n),2) if e not in edges)
    thresholds = range(-1,n+2)
    for kind in DESTINATIONS:
        g = Graph(n,missing if kind == 'clique' else edges,False)
        actual = [len(inventory(VertexSubset(g,n-k if kind=='vertex-cover' else k,kind))) for k in thresholds]
        assert actual == row[kind]
        for count, spectrum in zip(actual,row['spectra'],strict=True):
            assert count in spectrum
    return len(thresholds)*len(DESTINATIONS)


def main():
    memory = limit_memory(1450)
    stats = dict(lean_pairs=0,target_inventories=0,lean_large_tapes=0,python_large_tapes=0,sparse_cases=0)
    inputs = ('research/ranked_choices/fifteen_subset.py','research/ranked_choices/verify_subsets.py')
    local_roots = tuple(dict.fromkeys(ROOT/'research'/name for name in (
        'ranked_choices','color_tables','tsp','long_walks','mixed_radix','set_matching',
        'clique_partitions',*LOCAL,'exact_cover_columns/formal',
    )))
    program = f'import FifteenSubsetProbes\nnamespace {NAMESPACE}\nend {NAMESPACE}\n'
    profiles = (0,2,3)
    with checked_build(ROOT,modules=('FifteenSubsetProbes',),inputs=inputs,receipts=(NUMERIC,),
                       local_roots=local_roots,namespace=NAMESPACE,generated=program,
                       declarations=DECLARATIONS) as (replay,metadata):
        rows = replay(f'import {NAMESPACE}\nopen NPFormal',[
            f'  FifteenSubsetProbes.probe {b} true' for b in profiles
        ],1)
        by_exponent = {row['exponent']:row for row in rows}
        for source, source_id, b, source_words, unrank in (*cases(),extra_case()):
            check(source,source_id,b,source_words,unrank,None if b in (12,128) else by_exponent[b],stats)
        sparse = list(sparse_fixtures())
        rows = replay(f'import {NAMESPACE}\nopen NPFormal',[
            f'  FifteenSubsetProbes.sparse {n} {list(es)}' for n,es in sparse
        ],12)
        stats['sparse_cases'] = sum(check_spectrum(n,es,row) for (n,es),row in zip(sparse,rows,strict=True))
        for source, _, _, _ in refusals():
            try:
                fifteen_subset.build(source)
            except ValueError:
                continue
            raise AssertionError('Python accepted a rejected graph subset profile')
    report = dict(successful=True, scope='Minimum vertices over arbitrary signed thresholds, and '
                  'simultaneous vertex and conflict-count minima with inactive thresholds. Exact, '
                  'strict-factor and decision constructions at the three graph-subset endpoints. '
                  'The threshold-active sparse spectra constrain every improvement in conflict count.',
                  choice_ids=list(CHOICE_IDS), walk_ids=list(WALK_IDS), destinations=list(DESTINATIONS),
                  replay=stats, memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
