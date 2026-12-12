"""Replay the five-cycle ranked coloring constructors and checked lower bounds."""

import json
from functools import cache

from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.lean_checked_replay import checked_build

from . import fifteen_coloring
from .verify_fifteen import refusals
from .verify_numeric import CHOICE_IDS, LOCAL, ROOT, WALK_IDS, RECEIPT as NUMERIC, cases


RECEIPT = 'results/ranked-choice-fifteen-coloring-lean.json'
NAMESPACE = 'AuditedRankedChoiceColoring'
DECLARATIONS = tuple('NPFormal.' + name for name in (
    'ThreeColorWords.labeled', 'ThreeColorWords.binaryChoice', 'ThreeColorWords.growth_iff',
    'ThreeColorExtension.isolate', 'ThreeColorExtension.leaf', 'ThreeColorExtension.edge_count',
    'FiveCycleColorTape.cycle_count', 'FiveCycleColorTape.pinnedCycle_count',
    'FiveCycleColorTape.rawRank', 'FiveCycleColorTape.pinRank',
    'RankedFifteenColor.exactCode', 'RankedFifteenColor.strictCode',
    'RankedFifteenColor.normCode', 'RankedFifteenColor.normStrictCode',
    'RankedFifteenColor.lowerWords', 'RankedFifteenColor.taggedWords', 'RankedFifteenColor.rawDecision',
    'RankedFifteenColor.normalized', 'RankedFifteenColor.normalizedTagged', 'RankedFifteenColor.normDecision',
    'RankedFifteenColor.exact_vector', 'RankedFifteenColor.strict_vector',
    'RankedFifteenColor.normalized_vector', 'RankedFifteenColor.normalized_strict_vector',
    'ForestColorCounts.discover', 'ForestColorCounts.rootFactor', 'ForestColorCounts.count_factor',
    'ForestColorCounts.bit_capacity', 'ForestColorCounts.edge_lower', 'ForestColorCounts.forest_count',
    'ForestColorCounts.even_count', 'RankedFifteenColorMinimum.exact_minimum',
    'RankedFifteenColorMinimum.exact_impossible', 'RankedFifteenColorMinimum.strict_minimum',
    'RankedFifteenColorMinimum.factor_three_at_joint_minimum',
    'RankedFifteenColorMinimum.exact_count', 'RankedFifteenColorMinimum.strict_count',
    'RankedFifteenColorMinimum.factor_six_minima', 'RankedFifteenColorMinimum.factor_six_strict_vertices',
))


@cache
def inventory(target):
    return set(oracle_models(target))


def target_packet(target):
    return dict(n=target.graph.nvertices, edges=list(map(list, target.graph.edges)))


def check(source, source_id, b, source_words, unrank, row, stats):
    q = 15 << b
    ranks = range(q) if source_words is not None else (0, 1, 2, q // 2, q - 2, q - 1)
    by_rank = {i: unrank(i) for i in ranks}
    if source_words is not None:
        assert len(source_words) == q and set(by_rank.values()) == source_words
    for normalized, prefix in ((False, 'raw'), (True, 'norm')):
        decision = fifteen_coloring.build(source, normalized=normalized, contract='decision')
        assert decision.counting == 'decision_only' and inventory(decision.target) == {()}
        assert decision.encode(unrank(0)) == () and decision.decode(()) == unrank(0)
        assert target_packet(decision.target) == {'n': 0, 'edges': []}
        for key, contract in (('Exact', 'exact'), ('Strict', 'strict_division')):
            observed = row[prefix+key] if row is not None else None
            if not normalized and b == 0 and key == 'Exact':
                assert observed is None
                try:
                    fifteen_coloring.build(source, normalized=normalized, contract=contract)
                except ValueError:
                    stats['impossible_exact_profiles'] += 1
                    continue
                raise AssertionError('labeled 3-coloring accepted the impossible exact count')
            r = fifteen_coloring.build(source, normalized=normalized, contract=contract)
            assert r.source_id == source_id and r.source == source
            assert r.target_id == ('normalized-3-coloring' if normalized else '3-coloring')
            expected_factor = 1 if key == 'Exact' else 2 if not normalized and b == 0 else 3
            assert count_factor(r) == expected_factor
            assert r.counting == ('bijective' if expected_factor == 1 else 'constant_factor')
            assert r.predicted_size == r.target.size
            if normalized:
                n, m = b+6+(key=='Strict'), b+5
            elif b == 0:
                n, m = 5, 5
            else:
                n, m = b+4+(key=='Strict'), b+4
            assert (r.target.graph.nvertices, len(r.target.graph.edges)) == (n, m)
            if row is None:
                images = set()
                for w in by_rank.values():
                    for tag in range(expected_factor):
                        image = encode_with_tag(r, w, tag)
                        assert r.target.accepts(image) and decode_with_tag(r, image) == (w, tag)
                        images.add(image)
                assert len(images) == len(by_rank)*expected_factor
                stats['python_large_tapes'] += 1
                continue
            assert observed['target'] == target_packet(r.target)
            assert observed.get('factor', 1) == expected_factor
            seen = set()
            for entry in observed['pairs']:
                if key == 'Exact':
                    i, output, back = entry
                    tag = tag_back = 0
                else:
                    i, tag, output, back, tag_back = entry
                assert (i, tag) == (back, tag_back)
                w = by_rank[i]
                image = encode_with_tag(r, w, tag)
                assert list(image) == output and decode_with_tag(r, image) == (w, tag)
                seen.add(image)
            assert len(seen) == len(by_rank)*expected_factor
            if source_words is None:
                stats['large_tapes'] += 1
            else:
                actual = inventory(r.target)
                assert actual == seen and recover_count(r, len(actual)) == len(source_words)
                if expected_factor > 1:
                    assert len(actual) > len(source_words)
                stats['target_inventories'] += 1
            stats['lean_pairs'] += len(seen)


def main():
    memory = limit_memory(1450)
    inputs = ('research/ranked_choices/fifteen_coloring.py', 'research/ranked_choices/verify_coloring.py',
              'families/coloring.py')
    local_roots = tuple(dict.fromkeys(ROOT/'research'/name for name in (
        'ranked_choices', 'color_tables', 'tsp', 'long_walks', 'mixed_radix', 'set_matching',
        'clique_partitions', *LOCAL, 'exact_cover_columns/formal',
    )))
    program = f'import FifteenColorProbes\nimport RankedFifteenColorMinimum\nnamespace {NAMESPACE}\nend {NAMESPACE}\n'
    profiles = ((0, True), (2, True), (12, False))
    stats = dict(lean_pairs=0, target_inventories=0, large_tapes=0, python_large_tapes=0,
                 impossible_exact_profiles=0)
    with checked_build(ROOT, modules=('FifteenColorProbes', 'RankedFifteenColorMinimum'),
                       inputs=inputs, receipts=(NUMERIC,), local_roots=local_roots, namespace=NAMESPACE,
                       generated=program, declarations=DECLARATIONS) as (replay, metadata):
        rows = replay(f'import {NAMESPACE}\nopen NPFormal', [
            f'  FifteenColorProbes.probe {b} {str(full).lower()}' for b, full in profiles
        ], 1)
        by_exponent = {row['exponent']: row for row in rows}
        for source, source_id, b, source_words, unrank in cases():
            check(source, source_id, b, source_words, unrank, None if b == 128 else by_exponent[b], stats)
        for source, _, _, _ in refusals():
            for normalized in (False, True):
                try:
                    fifteen_coloring.build(source, normalized=normalized, contract='strict_division')
                except ValueError:
                    continue
                raise AssertionError('Python accepted a rejected coloring profile')
    report = dict(successful=True, scope='Exact labeled 3-coloring minima when b>0, exact '
                  'impossibility when b=0, and strict minima over every integer divisor for '
                  'count 15*2^b. Direct labeled and normalized witnesses and closed sizes.',
                  choice_ids=list(CHOICE_IDS), walk_ids=list(WALK_IDS), replay=stats, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(stats, flush=True)


if __name__ == '__main__':
    main()
