"""Check the two-suffix clique-partition portfolio against its emitted Python tapes."""

import json

from np.families.partitions import CliquePartition
from np.graphs import Graph
from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.graph_deletion.verify_fallback_routes import endpoint_instance
from np.research.lean_checked_replay import checked_build
from np.research.mixed_radix.numeric_routes import vector
from np.research.mixed_radix.verify_lean import RECEIPT as MIXED, raw_count

from . import mixed_numeric_portfolio as portfolio
from .partition_cnf_routes import lean_cases
from .verify import graph_packet
from .verify_numeric_frontier import RECEIPT as UNIFORM, check_target, current_routes, fixtures
from .verify_partition_cnf import HERE, LOCAL, ROOT


RECEIPT = 'results/clique-partition-mixed-portfolio-lean.json'
DECLARATIONS = tuple('NPFormal.' + name for name in (
    'DominatingRouteMenu.strict_extend', 'DominatingRouteMenu.reduced_iff',
    'DominatingRouteMenu.reduced_covers', 'DominatingRouteMenu.same_frontier_costs',
    'NumericPrefixPortfolio.mem_plans', 'NumericPrefixPortfolio.replace_uniform',
    'NumericPrefixPortfolio.best_eq', 'NumericPrefixPortfolio.mixed_same_vectors',
    'NumericPrefixPortfolio.mixed_covers', 'NumericPrefixPortfolio.mixed_members',
    'NumericPrefixPortfolio.withSuffix', 'NumericPrefixPortfolio.complete',
    'NumericPrefixPortfolio.oriented_count', 'NumericPrefixPortfolio.oriented_recovers',
    'NumericPrefixPortfolio.factor_same', 'NumericPrefixPortfolio.raw_members',
    'NumericPrefixPortfolio.frontier_spec', 'NumericPrefixPortfolio.mixed_frontier_costs',
    'NumericPrefixPortfolio.mixed_frontier_covers',
    'MemoizedPositionalSuffix.route_map', 'MemoizedNumericPortfolio.sack_eq',
    'MemoizedNumericPortfolio.part_eq',
    'CachedDigitColumns.reduction_map', 'CachedDigitColumns.compose_eq',
    'PartitionMixedTapes.tape_eq',
    'PartitionMixedPortfolio.choice_count', 'PartitionMixedPortfolio.choice_member',
    'PartitionMixedPortfolio.atEndpoint', 'PartitionMixedPortfolio.efficient_spec',
    'PartitionMixedPortfolio.efficient_mixed_costs', 'PartitionMixedPortfolio.efficient_mixed_covers',
    'PartitionMixedPortfolio.raw_domain', 'PartitionMixedPortfolio.efficient_raw_spec',
    'PartitionMixedPortfolio.efficient_raw_costs', 'PartitionMixedPortfolio.two_block_item_gap',
    'PartitionMixedPortfolio.cube_beats_sum', 'PartitionMixedPortfolio.cube_beats_knapsack',
))
INPUTS = (
    'research/clique_partitions/mixed_numeric_portfolio.py',
    'research/clique_partitions/verify_mixed_numeric.py',
)


def tradeoff():
    return CliquePartition(Graph(5, ((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3)), False), 3)


def check_fronts(sizes, whole, mixed, source, endpoint, divisor=None):
    proposed = portfolio.positional_frontier(source, endpoint, divisor=divisor)
    just_mixed = portfolio.positional_frontier(source, endpoint, mixed_only=True, divisor=divisor)
    assert tuple(map(tuple, whole)) == tuple(proposed)
    assert tuple(map(tuple, mixed)) == tuple(just_mixed)
    assert {sizes[r] for r in proposed} == {sizes[r] for r in just_mixed}


def check_raw(p, originals, lean_words, observed, sizes, stats):
    plans = portfolio.positional_plans(p, 'oriented-partition')
    for (r, build), row in zip(plans.items(), observed['raw'], strict=True):
        assert row['recipe'] == list(r)
        factor = count_factor(build)
        assert row['factor'] == factor == (2 if build.target.canonical.items else 1)
        if r[1] == 'mixed':
            assert factor == count_factor(plans[r[0], 'uniform'])
        tagged, images = [], set()
        for w in originals:
            for tag in range(factor):
                out = encode_with_tag(build, w, tag)
                assert decode_with_tag(build, out) == (w, tag)
                images.add(out)
                if w in lean_words:
                    tagged.append([list(w), tag, list(out), list(w), tag])
        assert len(images) == factor * len(originals) and sorted(row['words']) == sorted(tagged)
        n = len(build.target.canonical.items)
        if n <= 24:
            assert recover_count(build, raw_count(build.target.canonical)) == len(originals)
            stats['raw_counts'] += 1
        if factor == 2 and originals:
            assert len(images) > len(originals)
            stats['strict_positive'] += 1
        stats['tagged_pairs'] += len(images)
        stats['lean_tags'] += len(tagged)
    for divisor, pair in zip((None, 1, 2), observed['rawFrontiers'], strict=True):
        check_fronts(sizes, *pair, p, 'oriented-partition', divisor)
        stats['raw_fronts'] += 1


def check_profile(p, endpoint, witness_limit, observed, stats):
    assert observed['source'] == graph_packet(p)
    originals = sorted(oracle_models(p))
    palette = min(p.graph.nvertices, max(0, p.threshold))
    lean_words = set(sorted(originals, key=lambda w: sum(k * palette**i for i, k in enumerate(w)))[:witness_limit])
    built = portfolio.positional_plans(p, endpoint)
    sizes = {}
    for (route, reduction), seen in zip(built.items(), observed['target']['recipes'], strict=True):
        out = reduction.target
        assert count_factor(reduction) == 1
        assert seen['recipe'] == list(route)
        assert seen['instance'] == endpoint_instance(endpoint, out), (p, endpoint, route)
        sizes[route] = vector(endpoint, out)
        assert seen['size'] == list(sizes[route])
        images = {reduction.encode(w): w for w in originals}
        assert len(images) == len(originals)
        assert all(out.accepts(v) and reduction.decode(v) == w for v, w in images.items())
        expected = sorted([list(w), list(v), list(w)] for v, w in images.items() if w in lean_words)
        assert sorted(seen['words']) == expected
        check_target(out, set(images), stats)
        stats['exact_pairs'] += len(images)
        stats['lean_pairs'] += len(expected)
        stats['tapes'] += 1
    ordered = observed['target']
    check_fronts(sizes, ordered['frontier'], ordered['mixed'], p, endpoint)
    if endpoint == 'partition':
        check_raw(p, originals, lean_words, observed, sizes, stats)
    winner = portfolio.route_frontier(p, endpoint)
    if ('cube', 'exact') in winner:
        assert len(winner) == 1
        direct = winner['cube', 'exact']
        direct_size = vector(endpoint, direct.target)
        assert all(direct_size[0] < s[0] and all(x <= y for x, y in zip(direct_size, s, strict=True))
                   for s in sizes.values())
        assert all(direct.decode(direct.encode(w)) == w for w in originals)
        stats['cube_dispatches'] += 1
    stats['positive_profiles' if originals else 'negative_profiles'] += 1
    return sizes


def replay_large(replay, prelude, source, index, dimension):
    profile = f"(cases[{index}]'(by decide)) {dimension}"
    calls = [f'  PartitionMixedTapes.profile {profile} {offset} 2' for offset in range(0, 8, 2)]
    batches = replay(prelude, calls, 1)
    assert all(row['source'] == graph_packet(source) for row in batches)
    rows = [r for batch in batches for r in batch['recipes']]
    tags = [r for batch in batches for r in batch.get('raw', ())]
    factors = {tuple(r['recipe']): r['factor'] for r in tags}
    sizes = ','.join(f"({json.dumps(r['recipe'])},{r['size']},{factors.get(tuple(r['recipe']), 1)})"
                     for r in rows)
    call = f"  PartitionMixedTapes.frontiers {len(rows[0]['size'])} [{sizes}] {str(bool(tags)).lower()}"
    selection, = replay(prelude, [call], 1)
    return dict(source=graph_packet(source), target=dict(recipes=rows, frontier=selection['frontier'],
                                                        mixed=selection['mixed']),
                raw=tags, rawFrontiers=selection['rawFrontiers'])


def main():
    memory = limit_memory(1450)
    examples = (*fixtures(), tradeoff())
    namespace = 'AuditedPartitionMixedPortfolio'
    program = f'import PartitionMixedTapes\nnamespace {namespace}\nend {namespace}\n'
    intro = f'import {namespace}\nopen NPFormal\n'
    stats = dict.fromkeys(('tapes', 'exact_pairs', 'lean_pairs', 'tagged_pairs', 'lean_tags', 'strict_positive',
                          'raw_counts', 'raw_fronts', 'cube_dispatches', 'complete_target_inventories',
                          'independent_counts', 'positive_profiles', 'negative_profiles'), 0)
    found = {}
    with checked_build(ROOT, modules=('PartitionMixedTapes',), inputs=INPUTS, receipts=(MIXED, UNIFORM),
                       local_roots=(HERE, ROOT/'research/mixed_radix', *(ROOT/'research'/name for name in LOCAL)),
                       namespace=namespace, generated=program, declarations=DECLARATIONS) as (replay, metadata):
        prelude = intro + f'def cases : Array CliquePartitionWords.Instance := ({lean_cases(examples)}).toArray'
        for i, p in enumerate(examples):
            limit = 16 if p.graph.nvertices <= 3 else 0
            calls = [f"  PartitionMixedProbes.profile (cases[{i}]'(by decide)) {d} {limit}" for d in range(3)]
            reports = (replay(prelude, calls, 3 if limit else 1) if p != tradeoff()
                       else (replay_large(replay, prelude, p, i, d) for d in range(3)))
            for endpoint, row in zip(portfolio.ENDPOINTS[:3], reports, strict=True):
                compared = check_profile(p, endpoint, limit, row, stats)
                if endpoint == 'partition' and p == tradeoff():
                    found = {f'{head}/{tail}': list(v) for (head, tail), v in compared.items()}
        assert all(stats.values())
        expected = {'direct/uniform': [124, 163, 20212], 'compactThree/uniform': [123, 169, 20787],
                    'direct/mixed': [66, 91, 6006], 'compactThree/mixed': [89, 123, 10947]}
        assert all(found[k] == v for k, v in expected.items())
        assert tuple(portfolio.positional_frontier(tradeoff(), 'partition')) == (
            ('direct', 'mixed'), ('compact', 'mixed'))
    result = dict(successful=True, scope='Eight exact CP04 prefixes with either positional suffix at three '
                  'numeric endpoints. Equal full and mixed-only Pareto cost vectors, optionally filtered by '
                  'raw orientation divisor. The complete two-block Subset Sum and Knapsack direct cube strictly '
                  'improves every positional recipe. Cross-language semantics have finite replay coverage.',
                  source_profiles=len(examples), replay=stats, tradeoff=found, registered_routes=current_routes(),
                  memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(stats, flush=True)


if __name__ == '__main__':
    main()
