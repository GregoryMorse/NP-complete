"""Verify the exact and strict CNF frontiers at counts 15 times a power of two."""

import json
from itertools import combinations, combinations_with_replacement, product

from np.families.walks import LongestWalk
from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.lean_checked_replay import checked_build
from np.rubin import HamiltonianPath
from np.tsp import TSP

from . import complete_rank, ranked_fifteen
from .verify_complete_rank import HERE, LOCAL, ROOT, graph, packet
from .verify_complete_rank import RECEIPT as BASE


RECEIPT = 'results/ranked-fifteen-frontier-lean.json'
NAMESPACE = 'AuditedRankedFifteen'
SOURCE_IDS = ('longest-path', 'longest-cycle', 'undirected-hamiltonian-path', 'undirected-hamiltonian-cycle', 'tsp')
DECLARATIONS = tuple('NPFormal.' + name for name in (
    'OR4Optimality.pair_impossible', 'OR4Optimality.clause_minimum', 'OR4Optimality.occurrence_minimum',
    'RankedFifteenBounds.unary_power', 'RankedFifteenBounds.width_minimum', 'RankedFifteenBounds.exact_variables',
    'RankedFifteenBounds.strict_variables', 'RankedFifteenBounds.exact_minima', 'RankedFifteenBounds.strict_minima',
    'RankedFifteenCNF.radices_count', 'RankedFifteenCNF.power_width', 'RankedFifteenCNF.power_lengths',
    'RankedFifteenCNF.exact_count', 'RankedFifteenCNF.strict_count', 'RankedFifteenCNF.exact_vector',
    'RankedFifteenCNF.strict_vector', 'RankedFifteenCNF.exact', 'RankedFifteenCNF.strict', 'RankedFifteenCNF.decision',
    'RankedFifteenFrontier.narrow_exact_vector', 'RankedFifteenFrontier.narrow_strict_vector',
    'RankedFifteenFrontier.raw_vector', 'RankedFifteenFrontier.strict_raw_vector',
    'RankedFifteenFrontier.count_of_equiv', 'RankedFifteenFrontier.typed_exact_frontier',
    'RankedFifteenFrontier.typed_strict_frontier',
    'CompleteWalkFifteen.pathRank', 'CompleteWalkFifteen.cycleRank',
    'CompleteWalkFifteen.pathExact', 'CompleteWalkFifteen.cycleExact',
    'CompleteWalkFifteen.pathStrict', 'CompleteWalkFifteen.cycleStrict',
    'CompleteWalkFifteen.pathDecision', 'CompleteWalkFifteen.cycleDecision',
    'CompleteWalkFifteen.pathRaw', 'CompleteWalkFifteen.cycleRaw',
    'CompleteWalkFifteen.pathStrictRaw', 'CompleteWalkFifteen.cycleStrictRaw',
    'CompleteTourFifteen.pathRank', 'CompleteTourFifteen.cycleRank', 'CompleteTourFifteen.cost_bound',
    'CompleteTourFifteen.loose_tours', 'CompleteTourFifteen.tourRank',
))
EXPONENTS = (0, 1, 2, 3, 7, 32, 128)


def tour(weighted=True):
    weights = tuple(tuple((3 if i + j <= 2 else 1) if weighted and i != j else 0 for j in range(6))
                    for i in range(6))
    return TSP(weights, 18 if weighted else 0, 2, 5)


def fixtures():
    yield 'walkPath', LongestWalk(graph(5), 5), SOURCE_IDS[0]
    yield 'walkCycle', LongestWalk(graph(6), 6, 'longest-cycle'), SOURCE_IDS[1]
    yield 'path', HamiltonianPath(graph(5)), SOURCE_IDS[2]
    yield 'cycle', graph(6), SOURCE_IDS[3]
    yield 'tour false', tour(False), SOURCE_IDS[4]
    yield 'tour true', tour(), SOURCE_IDS[4]


def pair_spectrum():
    masks = []
    for arity in range(4):
        for labels in combinations(range(6), arity):
            for signs in product(range(2), repeat=arity):
                masks.append(sum(1 << word for word in range(64)
                                 if any((word >> j) & 1 == sign for j, sign in zip(labels, signs))))
    counts = {(a & b).bit_count() for a, b in combinations_with_replacement(masks, 2)}
    assert counts == {0, 16, 24, 28, 32, 36, 40, 42, 44, 48, 49, 50, 52, 56}
    assert not any(n > 0 and n % 15 == 0 for n in counts)
    return dict(rows=len(masks), pairs=len(masks)*(len(masks)+1)//2, spectrum=sorted(counts))


def samples(b):
    q = 15 << b
    return sorted({0, 1, 2, 3, 4, 5, 6, q//2, q-2, q-1})


def vector(target):
    return [target.parameters[k] for k in ('n', 'm', 'L', 'k')]


def check_ordinals(b, row, stats):
    q = 15 << b
    assert ranked_fifteen.exponent(q) == b
    for key, strict in (('exact', False), ('strict', True)):
        target, encode, decode = ranked_fifteen.codec(b, tagged=strict)
        assert row[key] == packet(target)
        assert row[key+'Vector'] == vector(target) == [b+5+strict, 3, 6, 2]
        pairs = []
        for rank in samples(b):
            for tag in range(1+strict):
                word = encode(rank, tag)
                assert decode(word) == (rank, tag)
                pairs.append([rank, tag, list(word), rank, tag] if strict else [rank, list(word), rank])
        assert row[key+'Pairs'] == pairs
        stats['lean_ordinal_pairs'] += len(pairs)
        if b <= 3:
            models = set(oracle_models(target))
            pairs = set(product(range(q), range(1+strict)))
            assert {encode(*p) for p in pairs} == models
            assert {decode(w) for w in models} == pairs
            stats['ordinal_inventories'] += 1
    for key, factor in (('raw', 1), ('rawStrict', 2)):
        target = complete_rank.interval(q*factor)
        assert row[key] == packet(target)
        assert row[key+'Vector'] == vector(target) == [b+3+factor, 1, 4, 4]
        if b <= 3:
            assert sum(1 for _ in oracle_models(target)) == q*factor
            stats['ordinal_inventories'] += 1


def check_source(source, source_id, observed, stats):
    _, walk = ranked_fifteen._walk_view(source)
    source_words = set(oracle_models(source))
    assert source_words == set(oracle_models(walk)) and len(source_words) == 60
    signed = [complete_rank._unrank(walk, i) for i in range(60)]
    for narrow in (False, True):
        d = ranked_fifteen.build(source, width_three=narrow, contract='decision')
        assert d.source == source and d.source_id == source_id and d.counting == 'decision_only'
        assert observed['decision'] == packet(d.target) and source.accepts(d.decode(()))
        assert tuple(oracle_models(d.target)) == ((),)
        for contract, factor in (('exact', 1), ('strict_division', 2)):
            r = ranked_fifteen.build(source, width_three=narrow, contract=contract)
            assert r.source == source and r.source_id == source_id
            assert r.target_id == ('3sat' if narrow else 'sat') and count_factor(r) == factor
            key = ('exact' if factor == 1 else 'strict') if narrow else ('raw' if factor == 1 else 'rawStrict')
            row = observed[key]
            assert row['target'] == packet(r.target)
            if factor == 2:
                assert row['factor'] == 2
            target_set = set(oracle_models(r.target))
            assert len(target_set) == 60*factor and recover_count(r, len(target_set)) == 60
            if factor == 2:
                assert len(target_set) > len(source_words)
            pairs = {(w, tag) for w in source_words for tag in range(factor)}
            assert {encode_with_tag(r, *p) for p in pairs} == target_set
            assert {decode_with_tag(r, w) for w in target_set} == pairs
            expected = []
            for w in signed:
                for tag in range(factor):
                    image = list(encode_with_tag(r, w, tag))
                    expected.append([list(w), image, list(w)] if factor == 1 else [list(w), tag, image, list(w), tag])
            assert row['pairs'] == expected
            stats['lean_source_pairs'] += len(expected)
            stats['source_inventories'] += 1


def main():
    memory = limit_memory(1450)
    inputs = ('research/long_walks/ranked_fifteen.py', 'research/long_walks/verify_fifteen_frontier.py',
              'tsp.py', 'rubin.py')
    prefix = f'import {NAMESPACE}\nopen NPFormal'
    program = f'import FifteenProbes\nnamespace {NAMESPACE}\nend {NAMESPACE}\n'
    stats = dict(lean_ordinal_pairs=0, lean_source_pairs=0, ordinal_inventories=0, source_inventories=0)
    with checked_build(ROOT, modules=('FifteenProbes',), inputs=inputs, receipts=(BASE,),
                       local_roots=(HERE, ROOT/'research/mixed_radix',
                                    *(ROOT/'research'/p for p in (*LOCAL, 'exact_cover_columns/formal'))),
                       namespace=NAMESPACE, generated=program, declarations=DECLARATIONS) as (replay, metadata):
        calls = [f'  FifteenProbes.ordinals {b} {samples(b)}' for b in EXPONENTS]
        for b, row in zip(EXPONENTS, replay(prefix, calls, 3), strict=True):
            check_ordinals(b, row, stats)
        cases = list(fixtures())
        calls = ['  FifteenProbes.'+call for call, _, _ in cases]
        for (_, p, source_id), observed in zip(cases, replay(prefix, calls, 2), strict=True):
            check_source(p, source_id, observed, stats)
    report = dict(successful=True, scope='For counts 15*2^b, all size vectors of arbitrary CNF targets '
                  'are dominated by one of two attained vectors per exact or strict contract. Within '
                  'width three the three-binary tape attains all minima. Strict lower bounds include '
                  'every integer factor greater than one.', source_ids=list(SOURCE_IDS), source_profiles=len(cases),
                  exponents=list(EXPONENTS), pair_spectrum=pair_spectrum(), replay=stats,
                  memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(stats, flush=True)


if __name__ == '__main__':
    main()
