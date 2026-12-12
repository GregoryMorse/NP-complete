"""Replay numeric target ranks and independently enumerate small witnesses."""

import json
from functools import cache
from itertools import product

from np.families.numeric import Knapsack
from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.lean_checked_replay import checked_build

from . import fifteen, fifteen_numeric
from .verify_fifteen import (
    CHOICE_IDS, HERE, LOCAL, ROOT, WALK_IDS, RECEIPT as CHOICES,
    choice_fixtures, refusals, walk_fixtures,
)
from ..long_walks import complete_rank, ranked_fifteen
from ..long_walks.verify_complete_rank import packet
from ..long_walks.verify_knapsack_payload import RECEIPT as KNAPSACK


RECEIPT = 'results/ranked-choice-fifteen-numeric-lean.json'
NAMESPACE = 'AuditedRankedChoiceNumeric'
DESTINATIONS = ('knapsack', 'subset-sum')
LAYOUTS = (('knapsack', 'compact'), ('subset-sum', 'compact'), ('subset-sum', 'one_bit'))
DECLARATIONS = tuple('NPFormal.' + name for name in (
    'SubsetDensity.branch', 'SubsetDensity.strip_zeros', 'SubsetDensity.chain_order',
    'SubsetDensity.three', 'SubsetDensity.positive_density', 'SubsetDensity.density',
    'RankedFifteenKnapsack.rank', 'RankedFifteenKnapsack.exact', 'RankedFifteenKnapsack.strict',
    'RankedFifteenKnapsack.decision', 'RankedFifteenKnapsack.exact_count',
    'RankedFifteenKnapsack.strict_count', 'RankedFifteenKnapsack.exact_vector',
    'RankedFifteenKnapsack.strict_vector', 'RankedFifteenKnapsack.decision_vector',
    'RankedFifteenKnapsack.exact_minimum', 'RankedFifteenKnapsack.strict_minimum',
    'RankedFifteenKnapsack.decision_minimum',
    'RankedFifteenSum.rank', 'RankedFifteenSum.exact', 'RankedFifteenSum.strict',
    'RankedFifteenSum.decision', 'RankedFifteenSum.exact_count', 'RankedFifteenSum.strict_count',
    'RankedFifteenSum.exact_vector', 'RankedFifteenSum.strict_vector',
    'RankedFifteenSum.decision_vector', 'RankedFifteenSum.item_bound',
    'RankedFifteenSum.one_bit_bound', 'RankedFifteenSum.coverage', 'RankedFifteenSum.exact_frontier',
    'RankedFifteenSum.strict_frontier', 'RankedFifteenSum.incomparable',
    'RankedFifteenSum.decision_minimum',
))


def target_packet(target):
    if isinstance(target, Knapsack):
        return packet(target)
    return dict(items=list(target.items), target=target.target, bits=[target.item_bits, target.target_bits])


def check_vector(target, b, tagged, layout, *, decision=False):
    free = b + tagged
    if isinstance(target, Knapsack):
        keys = ('n', 'b_w', 'b_p', 'b_W', 'b_P', 'integer_payload_bits')
        expected = (0, 1, 1, 1, 1, 2) if decision else (free + 4, 1, 1, 1, 1, 2 * free + 10)
    else:
        keys = ('n', 'b_a', 'b_T', 'integer_payload_bits')
        expected = (free + 15, 1, 1, free + 16) if layout == 'one_bit' else (free + 6, 1, 2, free + 8)
        if decision:
            expected = (0, 1, 1, 1)
    assert tuple(target.parameters[k] for k in keys) == expected


@cache
def inventory(target):
    return set(oracle_models(target))


def cases():
    for source, _, b, full in choice_fixtures():
        source_id, plan, negate = fifteen.analyze(source)
        source_words = (
            {w for w in product((False, True), repeat=plan.rows) if source.accepts(w)} if full else None
        )

        def unrank(i, plan=plan, negate=negate):
            bits = plan.unrank(i)
            return tuple(not bit for bit in bits) if negate else bits

        yield source, source_id, b, source_words, unrank
    for _, source, source_id in walk_fixtures():
        _, walk = ranked_fifteen._walk_view(source)
        yield source, source_id, 2, set(oracle_models(source)), lambda i, walk=walk: complete_rank._unrank(walk, i)


def check_case(source, source_id, b, source_words, unrank, row, stats):
    assert row['exponent'] == b
    q = 15 << b
    ranks = range(q) if source_words is not None else (0, 1, 2, q // 2, q - 2, q - 1)
    source_by_rank = {i: unrank(i) for i in ranks}
    if source_words is not None:
        assert len(source_words) == q and set(source_by_rank.values()) == source_words
    for destination, layout in LAYOUTS:
        shown = row['knapsack' if destination == 'knapsack' else layout]
        decision = fifteen_numeric.build(source, destination=destination, layout=layout, contract='decision')
        assert decision.counting == 'decision_only' and target_packet(decision.target) == shown['decision']
        assert inventory(decision.target) == {()} and decision.decode(()) == unrank(0)
        assert decision.encode(unrank(0)) == ()
        check_vector(decision.target, b, False, layout, decision=True)
        for key, contract, factor in (('exact', 'exact', 1), ('strict', 'strict_division', 2)):
            r = fifteen_numeric.build(source, destination=destination, layout=layout, contract=contract)
            assert (r.source, r.source_id, r.target_id) == (source, source_id, destination)
            assert r.predicted_size == r.target.size and count_factor(r) == factor
            assert r.counting == ('bijective' if factor == 1 else 'constant_factor')
            assert target_packet(r.target) == shown[key]['target']
            check_vector(r.target, b, factor == 2, layout)
            if factor == 2:
                assert shown[key]['factor'] == 2
            images = set()
            for entry in shown[key]['pairs']:
                if factor == 1:
                    i, image, back = entry
                    tag = tag_back = 0
                else:
                    i, tag, image, back, tag_back = entry
                assert i == back and tag == tag_back
                word = source_by_rank[i]
                target = encode_with_tag(r, word, tag)
                assert list(target) == image and decode_with_tag(r, target) == (word, tag)
                images.add(target)
            assert len(images) == len(ranks) * factor
            if source_words is None:
                stats['large_tapes'] += 1
            else:
                actual = inventory(r.target)
                assert actual == images and recover_count(r, len(actual)) == len(source_words)
                assert len(actual) == factor * len(source_words)
                if factor == 2:
                    assert len(actual) > len(source_words)
                stats['target_inventories'] += 1
            stats['lean_pairs'] += len(images)


def main():
    memory = limit_memory(1450)
    stats = dict(lean_pairs=0, target_inventories=0, large_tapes=0)
    profiles = ((0, True), (2, True), (12, False), (128, False))
    inputs = ('research/ranked_choices/fifteen_numeric.py', 'research/ranked_choices/verify_numeric.py',
              'families/numeric.py')
    with checked_build(ROOT, modules=('RankedNumericProbes',), inputs=inputs, receipts=(CHOICES, KNAPSACK),
                       local_roots=(HERE, ROOT/'research/long_walks', ROOT/'research/mixed_radix',
                                    ROOT/'research/set_matching',
                                    *(ROOT/'research'/p for p in (*LOCAL, 'exact_cover_columns/formal'))),
                       namespace=NAMESPACE, generated=f'import RankedNumericProbes\nnamespace {NAMESPACE}\n'
                       f'end {NAMESPACE}\n', declarations=DECLARATIONS) as (replay, metadata):
        rows = replay(f'import {NAMESPACE}\nopen NPFormal', [
            f'  RankedNumericProbes.probe {b} {str(full).lower()}' for b, full in profiles
        ], 1)
        by_exponent = {row['exponent']: row for row in rows}
        for source, source_id, b, source_words, unrank in cases():
            check_case(source, source_id, b, source_words, unrank, by_exponent[b], stats)
        for source, _, _, _ in refusals():
            for destination in DESTINATIONS:
                try:
                    fifteen_numeric.build(source, destination=destination)
                except ValueError:
                    continue
                raise AssertionError('Python accepted a rejected numeric profile')
    report = dict(successful=True, scope='Count-15*2^b Knapsack simultaneous minima and both Subset Sum '
                  'frontier points, for exact counting and all strict integer divisors. Shared checked '
                  'ranks give decision, exact and factor-two constructors on the guarded source cases.',
                  choice_ids=list(CHOICE_IDS), walk_ids=list(WALK_IDS), destinations=list(DESTINATIONS),
                  replay=stats, distinct_targets=inventory.cache_info().currsize, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(stats, flush=True)


if __name__ == '__main__':
    main()
