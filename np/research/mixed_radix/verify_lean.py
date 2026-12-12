"""Replay ordered mixed and uniform arithmetic tapes and their two witness maps."""

import json
from pathlib import Path

from np.families.numeric import SubsetSum
from np.formal.check_sat_subset_sum import bits, cases, code
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.registry import build_reduction, registry
from np.research.graph_deletion.verify_fallback_routes import model_count
from np.research.lean_checked_replay import checked_build
from np.routing import certified_primitive, route_registry

from . import numeric_routes as routes


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPT = 'results/sat-mixed-radix-lean.json'
DECLARATIONS = tuple('NPFormal.' + name for name in (
    'MixedSelectedSums.orderedIndex', 'MixedSelectedSums.fiber', 'MixedSelectedSums.weight',
    'MixedRadixBounds.last_lt', 'MixedRadixBounds.twice_eq',
    'SatMixedSum.size_formula', 'SatMixedSum.layoutEquiv', 'SatMixedSum.clause_digit',
    'SatMixedSum.target_fits', 'SatMixedSum.digit_fits', 'SatMixedSum.accepted_iff',
    'SatMixedSum.reduction', 'SatMixedSumBounds.item_le', 'SatMixedSumBounds.target_le',
    'SatMixedSumBounds.size_le', 'SatMixedSumBounds.fields_le', 'SatMixedSumBounds.payload_le',
    'SatMixedSumBounds.clause_radix_minimum', 'SatMixedSumBounds.variable_radix_minimum',
    'SatMixedPartition.mixed_total', 'SatMixedPartition.uniform_total',
    'SatMixedPartition.mixed_high', 'SatMixedPartition.uniform_high',
    'SatMixedPartition.anchor_le', 'SatMixedPartition.high_fields',
    'SatMixedPartition.partition_dominance', 'SatMixedRoutes.three', 'SatMixedRoutes.knapsack',
    'SatMixedRoutes.partition', 'SatMixedRoutes.rawPartition', 'SatMixedRoutes.sum_count',
    'SatMixedRoutes.partition_count', 'SatMixedRoutes.knapsack_count',
    'SatMixedRoutes.raw_factor', 'SatMixedRoutes.raw_division', 'SatMixedRoutes.parameters',
    'SatMixedRoutes.polynomial_payload', 'SatMixedRoutes.frontier_spec',
    'SatMixedRoutes.frontier_covers', 'SatMixedRoutes.sum_order', 'SatMixedRoutes.sack_order',
    'SatMixedRoutes.partition_order',
    'SatMixedRoutes.uniformSum', 'SatMixedRoutes.cached_sum_eq', 'SatMixedRoutes.partition_map',
    'SatMixedRoutes.rawRoute', 'SatMixedRoutes.frontier_eq',
    'SatMixedPartitionBoundaries.no_clause_items', 'SatMixedPartitionBoundaries.no_clause_vectors',
    'SatMixedPartitionBoundaries.no_var_vectors', 'SatMixedPartitionBoundaries.partition_order_all',
    'SatMixedPrefix.through', 'SatMixedPrefix.forgetWidth', 'SatMixedPrefix.sum_after',
    'SatMixedPrefix.sack_after', 'SatMixedPrefix.partition_after', 'SatMixedPrefix.frontier_spec',
    'SatMixedPrefix.rawAfter', 'SatMixedPrefix.raw_divisor',
))
INPUTS = (
    'research/mixed_radix/verify_lean.py', 'research/mixed_radix/mixed_radix.py',
    'research/mixed_radix/numeric_routes.py', 'research/graph_deletion/verify_fallback_routes.py',
    'formal/check_sat_subset_sum.py', 'transforms/numeric.py', 'encodings/partition_forward.py',
    'families/numeric.py', 'model.py', 'reductions.py', 'routing.py', 'registry.py',
    'reductions.json', 'routes.json', 'reduction_formulas.json', 'transforms/partitions.py',
    'encodings/partition_cnf.py',
)


def lean_instance(n, clauses):
    rows = ['[' + ','.join(f"⟨{abs(lit)-1},{str(lit > 0).lower()}⟩" for lit in row) + ']' for row in clauses]
    return f'⟨{n},[{",".join(rows)}]⟩'


def snapshot(endpoint, target):
    if endpoint == 'subset-sum':
        return dict(items=list(target.items), target=target.target, bits=[target.item_bits, target.target_bits])
    if endpoint == 'knapsack':
        return dict(weights=list(target.weights), profits=list(target.profits), capacity=target.capacity,
                    goal=target.goal, bits=[target.weight_bits, target.profit_bits,
                                           target.capacity_bits, target.goal_bits])
    if endpoint == 'oriented-partition':
        target = target.canonical
    return dict(items=list(target.items), bits=target.item_bits)


def raw_count(p):
    total = sum(p.items)
    if total % 2:
        return 0
    goal = total // 2
    return model_count(SubsetSum(p.items, goal, p.item_bits, max(1, goal.bit_length())))


def compare_codec(cnf, endpoint, recipe, observed, originals, stats):
    built = routes.build(cnf, endpoint, recipe)
    target = built.target
    assert snapshot(endpoint, target) == observed['target']
    if cnf.is_3cnf:
        narrow = routes.build(cnf, endpoint, recipe, source_id='3sat')
        assert narrow.target == target
    else:
        narrow = None
    raw = endpoint == 'oriented-partition'
    factor = count_factor(built)
    if raw:
        assert factor == observed['factor'] == (2 if target.canonical.items else 1)
    forward, backward, images = [], [], set()
    for w in originals:
        for tag in range(factor):
            v = encode_with_tag(built, w, tag)
            assert decode_with_tag(built, v) == (w, tag)
            if narrow:
                assert encode_with_tag(narrow, w, tag) == v and decode_with_tag(narrow, v) == (w, tag)
            record = [code(w), tag, code(v), code(w), tag] if raw else [code(w), code(v), code(w)]
            images.add(v)
            forward.append(record)
    assert sorted(forward) == sorted(observed['forward']), (recipe, endpoint, cnf)
    assert len(images) == factor * len(originals)
    stats['forward_pairs'] += len(forward)
    if raw and factor == 2 and originals:
        assert len(images) > len(originals)
        stats['strict_positive'] += 1
    n = target.parameters['n']
    if cnf.nvars <= 6 and n <= 24:
        amount = raw_count(target.canonical) if raw else model_count(target)
        assert recover_count(built, amount) == len(originals)
        stats['independent_counts'] += 1
    if n <= 9:
        for i in range(2**n):
            v = bits(i, n)
            if target.accepts(v):
                w, tag = decode_with_tag(built, v)
                assert cnf.accepts(w) and encode_with_tag(built, w, tag) == v and v in images
                backward.append([i, code(w), tag, i] if raw else [i, code(w), i])
        assert len(backward) == len(images)
        stats['complete_targets'] += 1
    assert sorted(backward) == sorted(observed['backward']), (recipe, endpoint, cnf)
    stats['backward_pairs'] += len(backward)
    stats['candidate_tapes'] += 1
    return target


def check(n, clauses, observed, stats):
    assert observed['source'] == dict(n=n, clauses=[list(row) for row in clauses])
    cnf = CNF(n, clauses)
    originals = [bits(i, n) for i in range(2**n) if cnf.accepts(bits(i, n))] if n <= 6 else []
    stats['source_profiles'] += 1
    if n <= 6:
        stats['source_worlds'] += 2**n
    for endpoint in routes.OBJECTIVES:
        data = observed[endpoint]
        old, new = (compare_codec(cnf, endpoint, recipe, result, originals, stats)
                    for recipe, result in zip(routes.RECIPES, data['candidates'], strict=True))
        sizes = routes.vector(endpoint, old), routes.vector(endpoint, new)
        assert tuple(data['frontier']) == tuple(routes.route_frontier(cnf, endpoint))
        assert all(a <= b for a, b in zip(sizes[1], sizes[0], strict=True))
        stats['smaller_' + endpoint] += sizes[0] != sizes[1]
        if endpoint == 'partition':
            for recipe, canonical, raw in zip(routes.RECIPES, (old, new), observed['oriented-partition'], strict=True):
                target = compare_codec(cnf, 'oriented-partition', recipe, raw, originals, stats)
                assert target.canonical == canonical


def replay_checks(replay, namespace):
    stats = dict.fromkeys(('source_profiles', 'source_worlds', 'candidate_tapes', 'forward_pairs', 'backward_pairs',
                          'strict_positive', 'independent_counts', 'complete_targets',
                          'smaller_subset-sum', 'smaller_knapsack', 'smaller_partition'), 0)
    small, large = [], []
    for n, rows in cases():
        group = small if n <= 3 and len(rows) <= 2 and max(map(len, rows), default=0) <= 2 else large
        group.append((n, rows))
    batches = [small[i:i+24] for i in range(0, len(small), 24)]
    # Keep unusually wide clauses and the eight-clause boundary profiles isolated.
    batches.extend([profile] for profile in large)
    for batch in batches:
        data = ','.join(lean_instance(n, rows) for n, rows in batch)
        first = stats['source_profiles']
        prelude = f'import {namespace}\nopen NPFormal\ndef inputs{first} : Array CNF := #[{data}]'
        calls = [f"  SatMixedProbes.profile (inputs{first}[{i}]'(by decide)) true" for i in range(len(batch))]
        for (n, rows), record in zip(batch, replay(prelude, calls, len(calls)), strict=True):
            check(n, rows, record, stats)
    assert all(stats.values())
    return stats


def checked_consumers():
    definitions = registry()
    peers = list(routes.registered_consumers(definitions, route_registry()))
    entries = {item['id']: item for item in definitions['implementations']}
    for row in peers:
        relation = row['source']
        for key in row['prefix']:
            item = entries[key]
            assert certified_primitive(item) and item['source'] == relation
            relation = item['target']
        assert relation == row['width']
    return peers


def prefix_checks():
    from np.families.partitions import CliquePartition
    from np.graphs import Graph
    from np.lab import oracle_models

    p = CliquePartition(Graph(3, ((0, 1), (1, 2)), False), 2)
    rejected = CliquePartition(Graph(0, (), False), -1)
    profiles = 0
    for source in (p, rejected):
        originals = tuple(oracle_models(source))
        for key in ('CP04-sat-direct', 'CP04-3sat-binary'):
            prefix = build_reduction(key, source)
            for endpoint in (*routes.OBJECTIVES, 'oriented-partition'):
                before = routes.through_prefix(prefix, endpoint, 'uniform')
                after = routes.through_prefix(prefix, endpoint, 'mixed')
                assert all(a <= b for a, b in zip(routes.vector(endpoint, after.target),
                                                  routes.vector(endpoint, before.target), strict=True))
                for built in (before, after):
                    count = count_factor(built)
                    images = {encode_with_tag(built, w, tag): (w, tag)
                              for w in originals for tag in range(count)}
                    assert len(images) == count * len(originals)
                    assert all(decode_with_tag(built, image) == expected for image, expected in images.items())
                    profiles += 1
    return profiles


def main():
    memory = limit_memory(1450)
    namespace = 'AuditedSatMixedRadix'
    generated = f'import SatMixedProbes\nimport SatMixedPrefix\nnamespace {namespace}\nend {namespace}\n'
    with checked_build(ROOT, modules=('SatMixedProbes', 'SatMixedPrefix'), inputs=INPUTS, receipts=(),
                       local_roots=(HERE, ROOT/'research/graph_deletion'), namespace=namespace,
                       generated=generated, declarations=DECLARATIONS) as (replay, metadata):
        stats = replay_checks(replay, namespace)
        consumers = checked_consumers()
        stats['composed_prefix_profiles'] = prefix_checks()
    report = dict(successful=True, scope='Exact SAT and 3SAT positional numeric routes with a separate raw '
                  'Partition orientation contract. Optimal radices with fixed slack rows and no carries '
                  'on any subset. Size comparison with the registered uniform route for every input, '
                  'including both empty boundary cases. Cross-language '
                  'correspondence is checked on finite tapes and witness inventories.',
                  replay=stats, registered_consumers=consumers, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(stats, flush=True)


if __name__ == '__main__':
    main()
