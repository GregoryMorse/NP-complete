"""Replay factorial walk ranks and the SAT and Knapsack targets they drive."""

from collections import Counter
from itertools import combinations, permutations, product
import json

from np.families.walks import LongestWalk
from np.graphs import Graph
from np.lab import models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.lean_checked_replay import checked_build

from . import complete_rank as sat, rank_knapsack as knapsack
from .verify_narrow_frontier import RECEIPT as NARROW
from .verify_walk_live import HERE, LOCAL, ROOT


RECEIPT = 'results/complete-walk-rank-lean.json'
INTERVAL = 'results/exact-cover-ranked-cnf-lean.json'
DECLARATIONS = tuple('NPFormal.' + name for name in (
    'OrientedPermutationRank.skip_lt', 'OrientedPermutationRank.shorter_order',
    'OrientedPermutationRank.factorial_half', 'OrientedPermutationRank.rank',
    'OrientedPermutationRank.exchange_order', 'OrientedPermutationRank.ends',
    'CompleteWalkRank.pathEnds', 'CompleteWalkRank.pathRank', 'CompleteWalkRank.cycleRank',
    'CompleteWalkRank.cycle_clamp',
    'CompleteWalkSAT.pathExact', 'CompleteWalkSAT.cycleExact', 'CompleteWalkSAT.pathStrict',
    'CompleteWalkSAT.cycleStrict', 'CompleteWalkSAT.pathDecision', 'CompleteWalkSAT.cycleDecision',
    'CompleteWalkSAT.pathThree', 'CompleteWalkSAT.cycleThree', 'CompleteWalkSAT.narrowStrict',
    'CompleteWalkSAT.exact_variables', 'CompleteWalkSAT.strict_variables',
    'CompleteWalkSAT.fixed_rank_minimum', 'CompleteWalkSAT.strict_shape',
    'CompleteWalkSAT.narrow_shape', 'CompleteWalkSAT.narrow_same_excess',
    'CompleteWalkSAT.narrow_exact_variables', 'CompleteWalkSAT.narrow_strict_variables',
    'RankedCNF.emitted_count', 'RankedCNF.emitted_lengths',
    'RankThresholdWeights.semantics', 'RankThresholdWeights.minimal', 'RankThresholdWeights.cached_eq',
    'RankKnapsack.emit_eq',
    'RankKnapsack.code', 'RankKnapsack.freeCode', 'RankKnapsack.emitted_vector', 'RankKnapsack.strict_vector',
    'RankKnapsack.exact_items', 'RankKnapsack.strict_items', 'RankKnapsack.fixed_fields',
    'RankKnapsack.strict_fixed_fields', 'RankKnapsack.path', 'RankKnapsack.cycle',
))
INPUTS = (
    'research/long_walks/verify_complete_rank.py', 'research/long_walks/complete_rank.py',
    'research/long_walks/rank_knapsack.py', 'families/walks.py', 'families/numeric.py',
    'encodings/binary_domains.py', 'model.py', 'graphs.py', 'reductions.py', 'lab.py',
)


def graph(n):
    return Graph(n, tuple(combinations(range(n), 2)), False)


def sources():
    for cyclic in (False, True):
        kind = 'longest-cycle' if cyclic else 'longest-path'
        for n in (*range(3 if cyclic else 2, 8), 12, 24):
            yield LongestWalk(graph(n), n, kind)
    yield LongestWalk(graph(3), -4, 'longest-cycle')


def canonical_words(source):
    n = source.graph.nvertices
    tails = permutations(range(int(source.cyclic), n))
    for w in tails:
        if w[0] < w[-1]:
            yield (0, *w) if source.cyclic else w


def threshold_checks():
    return [(n, cap) for n in range(7) for cap in range(1 << n)]


def check_threshold(n, cap, observed):
    weights, capacity = knapsack.threshold_weights(n, cap)
    assert observed == dict(bits=n, cutoff=cap, weights=list(weights), capacity=capacity)
    for value in range(1 << n):
        total = sum(w for i, w in enumerate(weights) if value & (1 << i))
        assert (total <= capacity) == (value <= cap)


def brute_threshold_minima():
    """Enumerate competing integer tapes for every prefix they can realize."""
    witnessed = 0
    for n in range(4):
        for a in product(range(5), repeat=n):
            costs = [sum(w for i, w in enumerate(a) if v & (1 << i)) for v in range(1 << n)]
            for b in range(sum(a) + 2):
                admitted = tuple(cost <= b for cost in costs)
                count = sum(admitted)
                if admitted != tuple(v < count for v in range(1 << n)):
                    continue
                weights, capacity = knapsack.threshold_weights(n, count - 1)
                assert capacity <= b and all(x <= y for x, y in zip(weights, a, strict=True))
                witnessed += 1
    return witnessed


def packet(target):
    if hasattr(target, 'clauses'):
        return dict(n=target.nvars, clauses=list(map(list, target.clauses)))
    return dict(weights=list(target.weights), profits=list(target.profits),
                capacity=target.capacity, goal=target.goal,
                bits=[target.weight_bits, target.profit_bits, target.capacity_bits, target.goal_bits])


def vector(target, keys):
    return tuple(target.parameters[k] for k in keys)


def check_decision(p, seen):
    for code, recipe in (('decision', sat), ('numericDecision', knapsack)):
        r = recipe.build(p, contract='decision')
        assert seen[code] == packet(r.target) and r.counting == 'decision_only'
        assert tuple(models(r.target)) == ((),) and p.accepts(r.decode(()))
        assert r.encode(r.decode(())) == ()


def check_profile(p, observed, limit, stats):
    q = sat.count(p)
    assert observed['count'] == q
    check_decision(p, observed)
    n = p.graph.nvertices
    rank_ids = list(range(min(q, limit)))
    lean_words = [sat._unrank(p, i) for i in rank_ids]
    assert observed['ranks'] == [[i, list(w)] for i, w in zip(rank_ids, lean_words, strict=True)]
    if n <= 7:
        originals = tuple(canonical_words(p))
        assert len(originals) == q and all(p.accepts(w) for w in originals)
        assert {sat._rank(p, w) for w in originals} == set(range(q))
    else:
        ranks = {0, 1, q // 3, q // 2, q - 2, q - 1}
        originals = tuple(sat._unrank(p, i) for i in sorted(ranks))
        assert all(p.accepts(w) for w in originals)
        assert {sat._rank(p, w) for w in originals} == ranks
    sizes = {}
    for code, recipe, narrow in (('sat', sat, False), ('three', sat, True),
                                 ('knapsack', knapsack, False)):
        options = dict(width_three=narrow) if recipe is sat else {}
        exact = recipe.build(p, **options)
        strict = recipe.build(p, contract='strict_division', **options)
        for name, r, d in ((code, exact, 1), ('raw' + code.title(), strict, 2)):
            row = observed[name]
            assert row['target'] == packet(r.target), (p, name)
            assert count_factor(r) == d
            if d == 2:
                assert row['factor'] == 2
            words = {encode_with_tag(r, w, tag) for w in originals for tag in range(d)}
            assert len(words) == d * len(originals)
            assert all(encode_with_tag(r, *decode_with_tag(r, w)) == w for w in words)
            if n <= 7:
                target = set(models(r.target))
                assert target == words and recover_count(r, len(target)) == q
                if d == 2:
                    assert len(target) > q
                stats['target_inventories'] += 1
            if recipe is sat:
                sizes[name] = vector(r.target, ('n', 'm', 'L', 'k'))
                assert sizes[name] == sat.cnf_vector(q * d, width_three=narrow)
            else:
                dims = vector(r.target, ('n', 'b_w', 'b_p', 'b_W', 'b_P', 'integer_payload_bits'))
                sizes[name] = dims
                assert observed['numericVector' if d == 1 else 'rawNumericVector'] == list(dims)
                assert dims[0] == (q - 1).bit_length() + d - 1
            expected = []
            for w in lean_words:
                for tag in range(d):
                    image = list(encode_with_tag(r, w, tag))
                    expected.append([list(w), image, list(w)] if d == 1 else
                                    [list(w), tag, image, list(w), tag])
            assert row['pairs'] == expected, (p, name)
            stats['lean_pairs'] += len(expected)
            stats['python_pairs'] += len(words)
            stats['completed_tapes'] += 1
    for mode in ('sat', 'three', 'knapsack'):
        a = sizes[mode]
        b = sizes['raw' + mode.title()]
        assert b[0] == a[0] + 1
        assert b[1:] == a[1:] if mode != 'knapsack' else b[1:-1] == a[1:-1]
    return sizes


def main():
    memory = limit_memory(1450)
    namespace = 'AuditedCompleteWalkRank'
    program = f'import CompleteRankProbes\nnamespace {namespace}\nend {namespace}\n'
    prelude = f'import {namespace}\nopen NPFormal'
    stats = Counter()
    fixtures = list(sources())
    examples = {}
    with checked_build(ROOT, modules=('CompleteRankProbes',), inputs=INPUTS, receipts=(NARROW, INTERVAL),
                       local_roots=(HERE, ROOT/'research/mixed_radix',
                                    *(ROOT/'research'/p for p in (*LOCAL, 'exact_cover_columns/formal'))),
                       namespace=namespace, generated=program, declarations=DECLARATIONS) as (replay, metadata):
        thresholds = threshold_checks()
        calls = [f'  CompleteRankProbes.threshold {n} {b}' for n, b in thresholds]
        for (n, b), row in zip(thresholds, replay(prelude, calls, 32), strict=True):
            check_threshold(n, b, row)
            stats['threshold_profiles'] += 1
        stats['competing_weight_tapes'] = brute_threshold_minima()
        for p in fixtures:
            order = p.graph.nvertices
            mode = 'cycle' if p.cyclic else 'path'
            limit = sat.count(p) if order <= 5 else (3 if order <= 7 else 0)
            extension = order - (3 if p.cyclic else 2)
            row, = replay(prelude, [f'  CompleteRankProbes.{mode} {extension} {limit}'], 1)
            sizes = check_profile(p, row, limit, stats)
            if order == 5:
                examples[p.kind] = sizes
    report = dict(successful=True, scope='Complete undirected spanning paths and cycles. Typed direct '
                  'SAT, 3SAT and Knapsack routes with exact parsimony or an explicit independent two-tag codec. '
                  'Arbitrary-target raw SAT variable and Knapsack item minima, plus fixed binary rank decoder size minima.',
                  source_profiles=len(fixtures), replay=dict(stats), examples=examples,
                  memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(stats, flush=True)


if __name__ == '__main__':
    main()
