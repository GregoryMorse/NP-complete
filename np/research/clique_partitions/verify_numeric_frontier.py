"""Replay the scoped exact portfolios and sharp numeric cube references."""

import json
from itertools import combinations, product

from np.families.partitions import CliquePartition
from np.graphs import Graph
from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.registry import registry
from np.research.graph_deletion.verify_fallback_routes import endpoint_instance, model_count
from np.research.lean_checked_replay import checked_build
from np.routing import build_path, certified_primitive, route_registry

from . import numeric_frontier as plans
from .numeric_cube import cube_reduction
from .partition_cnf_routes import lean_cases
from .verify import graph_packet
from .verify_partition_cnf import HERE, LOCAL, RECEIPT as BINARY, ROOT
from .verify_partition_one_hot import RECEIPT as ONE_HOT


RECEIPT = 'results/clique-partition-numeric-frontier-lean.json'
DECLARATIONS = tuple('NPFormal.' + name for name in (
    'PartitionNumericFrontier.recipes_complete', 'PartitionNumericFrontier.same_sum_suffix',
    'PartitionNumericFrontier.cached_sum_eq', 'PartitionNumericFrontier.subsetSum',
    'PartitionNumericFrontier.subset_sum_items',
    'PartitionNumericFrontier.knapsack', 'PartitionNumericFrontier.partition',
    'PartitionNumericFrontier.frontier_eq', 'PartitionNumericFrontier.frontier_nondominated',
    'PartitionNumericFrontier.frontier_covers',
    'PartitionNumericFrontier.decision', 'PartitionNumericFrontier.rawPartition',
    'PartitionNumericFrontier.raw_divisor', 'PartitionNumericCube.zeroWitnesses',
    'PartitionNumericCube.zero_fields', 'PartitionNumericCube.sum_minimum_of_capacity',
    'PartitionNumericCube.sack_minimum_of_capacity', 'PartitionNumericCube.exact',
    'PartitionNumericCube.exact_sum_minimum', 'PartitionNumericCube.exact_sack_minimum',
    'PartitionNumericCube.strict_capacity', 'PartitionNumericCube.factorTwo',
    'PartitionNumericCube.strict_sum_minimum', 'PartitionNumericCube.strict_sack_minimum',
    'PartitionNumericCube.always_satisfiable', 'PartitionNumericCube.decision_minima',
    'PartitionNumericCube.exact_improves_registered_items',
))
INPUTS = (
    'research/clique_partitions/numeric_cube.py', 'research/clique_partitions/numeric_frontier.py',
    'research/clique_partitions/verify_numeric_frontier.py',
    'research/graph_deletion/verify_fallback_routes.py', 'families/numeric.py', 'transforms/numeric.py',
    'encodings/partition_forward.py', 'encodings/size_maps.py',
    'registry.py', 'reductions.py', 'routing.py', 'formulas.py',
    'reductions.json', 'routes.json', 'reduction_formulas.json',
)


def clique(n, bound):
    return CliquePartition(Graph(n, tuple(combinations(range(n), 2)), False), bound)


def fixtures():
    return (
        clique(0, -1), clique(0, 0), clique(1, -(2**128)), clique(1, 2**128),
        clique(2, 0), clique(2, 2), clique(4, 2), clique(4, 4),
        CliquePartition(Graph(2, (), False), 1),
        CliquePartition(Graph(3, ((0, 1), (1, 2)), False), 2),
        CliquePartition(Graph(4, ((0, 2), (1, 3)), False), 3),
        CliquePartition(Graph(4, ((0, 1),), False), 2),
    )


def current_routes():
    entries = {item['id']: item for item in registry()['implementations']}
    catalogue = route_registry()['routes']
    registered = {}
    for destination in plans.TAILS:
        paths = plans.paths(destination)
        for steps in paths.values():
            relation = plans.SOURCE
            for step in steps:
                item = entries[step]
                assert certified_primitive(item) and item['source'] == relation, (step, relation)
                relation = item['target']
            assert relation == destination
        registered[destination] = {r['id']: list(r['steps']) for r in catalogue
                                   if r['source'] == plans.SOURCE and r['target'] == destination
                                   and r['counting'] == 'bijective' and tuple(r['steps']) in paths.values()}
        assert registered[destination]
    return registered


def check_target(p, images, stats):
    n = p.parameters['witness_bits']
    if n <= 26:
        assert model_count(p) == len(images)
        stats['independent_counts'] += 1
    if n <= 12:
        assert {w for w in product((False, True), repeat=n) if p.accepts(w)} == images
        stats['complete_target_inventories'] += 1


def raw_partition(target, originals, recipe, reduction, stats):
    factor = 2 if target.items else 1
    pairs, images = [], set()
    total = sum(target.items)
    for word in originals:
        bits = reduction.encode(word)
        for tag in range(factor):
            oriented = tuple(not b for b in bits) if tag else bits
            assert 2 * sum(a for a, b in zip(target.items, oriented) if b) == total
            marked = int(bool(oriented and oriented[0]))
            back = tuple(not b for b in oriented) if marked else oriented
            assert reduction.decode(back) == word and marked == tag
            pairs.append([list(word), tag, list(oriented), list(word), marked])
            images.add(oriented)
    assert len(images) == factor * len(originals) and len(images) // factor == len(originals)
    if factor > 1 and originals:
        assert len(images) > len(originals)
        stats['strict_raw_positive_profiles'] += 1
    if not originals:
        assert not images
        stats['raw_zero_profiles'] += 1
    if len(target.items) <= 12:
        complete = {w for w in product((False, True), repeat=len(target.items))
                    if 2 * sum(a for a, b in zip(target.items, w) if b) == total}
        assert complete == images
        stats['complete_raw_inventories'] += 1
    stats['raw_tagged_pairs'] += len(pairs)
    return dict(recipe=recipe, factor=factor, words=sorted(pairs))


def check_portfolio(p, destination, observed, stats, witness_limit):
    assert observed['source'] == graph_packet(p)
    originals = sorted(oracle_models(p))
    cap = min(p.graph.nvertices, max(0, p.threshold))
    lean_words = set(sorted(originals, key=lambda w: sum(label * cap**i for i, label in enumerate(w)))[:witness_limit])
    records, raw, sizes = [], [], {}
    for name, steps in plans.paths(destination).items():
        built = build_path(plans.SOURCE, steps, p)
        target = built.target
        assert count_factor(built) == 1
        images = {built.encode(w): w for w in originals}
        assert len(images) == len(originals)
        assert all(target.accepts(v) and built.decode(v) == w and built.encode(built.decode(v)) == v
                   for v, w in images.items())
        check_target(target, set(images), stats)
        sizes[name] = plans.size_vector(destination, target)
        records.append(dict(recipe=name, instance=endpoint_instance(destination, target),
                            size=list(sizes[name]), words=sorted(
                                [list(w), list(v), list(w)] for v, w in images.items() if w in lean_words)))
        if destination == 'partition':
            raw_row = raw_partition(target, originals, name, built, stats)
            raw_row['words'] = [row for row in raw_row['words'] if tuple(row[0]) in lean_words]
            stats['lean_raw_tagged_pairs'] += len(raw_row['words'])
            raw.append(raw_row)
        stats['exact_pairs'] += len(images)
        stats['lean_exact_pairs'] += len(lean_words)
        stats['routes_checked'] += 1
        stats['positive_routes' if originals else 'negative_routes'] += 1
        if name.endswith('Chain'):
            intermediates = built.metadata['parameter_snapshots']
            if intermediates[1]['source_parameters']['k'] > 3:
                assert intermediates[1]['target_parameters']['k'] <= 3
                stats['live_width_detours'] += 1
    target = observed['target']
    for row in target['recipes'] + observed['raw']:
        row['words'].sort()
    assert target['recipes'] == records, (p, destination, 'numeric tape or witness mismatch')
    assert observed['raw'] == raw, (p, 'orientation mismatch')
    frontier = plans.nondominated(sizes)
    assert list(frontier) == target['frontier']
    assert tuple(plans.route_frontier(p, destination)) == frontier
    stats['dominated_recipes'] += len(records) - len(frontier)
    return dict(n=p.graph.nvertices, edges=len(p.graph.edges), bound=p.threshold, destination=destination,
                vectors={name: list(cost) for name, cost in sizes.items()}, frontier=list(frontier),
                source_witnesses=len(originals), lean_source_witnesses=len(lean_words))


def check_cube(p, observed, stats):
    assert observed['source'] == graph_packet(p)
    originals = sorted(oracle_models(p))
    sizes = []
    for policy in ('decision', 'exact', 'division'):
        sizes.append([])
        for destination in ('subset-sum', 'knapsack'):
            ref = cube_reduction(p, destination, policy)
            sizes[-1].append(list(plans.size_vector(destination, ref.target)))
            if policy == 'decision':
                assert ref.target.accepts(()) and p.accepts(ref.decode(())) and len(originals) > 1
                continue
            factor = count_factor(ref)
            rows, images = [], set()
            for word in originals:
                for tag in range(factor):
                    image = encode_with_tag(ref, word, tag)
                    back, recovered_tag = decode_with_tag(ref, image)
                    assert back == word and recovered_tag == tag
                    images.add(image)
                    row = [list(word), list(image), list(back)] if factor == 1 else [
                        list(word), tag, list(image), list(back), recovered_tag]
                    rows.append(row)
            assert sorted(observed[policy]) == sorted(rows)
            check_target(ref.target, images, stats)
            assert recover_count(ref, len(images)) == len(originals)
            if policy == 'division':
                assert len(images) == 2 * len(originals) > len(originals)
            stats['cube_pairs'] += len(rows)
    assert sizes == observed['sizes']
    n = p.graph.nvertices
    assert sizes == [[[0, 1, 1, 1], [0, 1, 1, 1, 1, 2]],
                     [[n - 1, 1, 1, n], [n - 1, 1, 1, 1, 1, 2*n]],
                     [[n, 1, 1, n + 1], [n, 1, 1, 1, 1, 2*n + 2]]]
    for destination in ('subset-sum', 'knapsack'):
        exact = cube_reduction(p, destination)
        for built in plans.route_frontier(p, destination).values():
            assert exact.target.parameters['n'] < built.target.parameters['n']
            assert all(a <= b for a, b in zip(plans.size_vector(destination, exact.target),
                                             plans.size_vector(destination, built.target), strict=True))


def main():
    memory = limit_memory(1450)
    registered = current_routes()
    cases = fixtures()
    cubes = (clique(2, 2), clique(4, 2), clique(5, 2))
    namespace = 'AuditedPartitionNumericFrontier'
    program = f'import PartitionNumericProbes\nnamespace {namespace}\nend {namespace}\n'
    intro = f'import {namespace}\nopen NPFormal\n'
    stats = dict.fromkeys(('routes_checked', 'positive_routes', 'negative_routes', 'exact_pairs', 'raw_tagged_pairs',
                          'lean_exact_pairs', 'lean_raw_tagged_pairs',
                          'strict_raw_positive_profiles', 'raw_zero_profiles', 'cube_pairs',
                          'complete_target_inventories', 'independent_counts', 'complete_raw_inventories',
                          'live_width_detours', 'dominated_recipes'), 0)
    records = []
    with checked_build(ROOT, modules=('PartitionNumericProbes',), inputs=INPUTS,
                       receipts=(BINARY, ONE_HOT),
                       local_roots=(HERE, *(ROOT/'research'/name for name in LOCAL)), namespace=namespace,
                       generated=program, declarations=DECLARATIONS) as (replay, metadata):
        prelude = intro + f'def cases : Array CliquePartitionWords.Instance := ({lean_cases(cases)}).toArray'
        endpoints = [(p, destination, 16 if p.graph.nvertices <= 3 else 0, i, d)
                     for i, p in enumerate(cases) for d, destination in enumerate(plans.TAILS)]
        for start in range(0, len(endpoints), 3):
            batch = endpoints[start:start + 3]
            calls = [f"  PartitionNumericProbes.portfolio (cases[{i}]'(by decide)) {d} {limit}"
                     for _, _, limit, i, d in batch]
            for (p, destination, limit, _, _), row in zip(batch, replay(prelude, calls, 3), strict=True):
                records.append(check_portfolio(p, destination, row, stats, limit))
        declarations = '\n'.join(f'def cube{i} : CliquePartitionWords.Instance := {lean_cases([p])[1:-1]}'
                                for i, p in enumerate(cubes))
        calls = [f'  PartitionNumericProbes.cube cube{i} (by decide) (by decide) (by decide)'
                 for i in range(len(cubes))]
        for p, row in zip(cubes, replay(intro + declarations, calls, 3), strict=True):
            check_cube(p, row, stats)
        assert all(stats.values())
    report = dict(successful=True, scope='Eight CP04 positional routes to each numeric endpoint, plus sharp '
                  'complete two-block Subset Sum and Knapsack targets. Raw Partition orientation uses the '
                  'same tape. Cross-language correspondence is replayed on finite profiles.',
                  registered_routes=registered, profiles=records, cube_profiles=len(cubes),
                  replay=stats, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(stats, flush=True)


if __name__ == '__main__':
    main()
