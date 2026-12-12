"""Replay fixed and endpoint-sensitive path-to-cycle witnesses."""
from itertools import combinations, product
import json

from np.graphs import Graph, brute_cycles
from np.registry import build_reduction
from np.rubin import HamiltonianPath, brute_paths, path_to_cycle


def pairs(n, directed):
    return (tuple((u, v) for u, v in product(range(n), repeat=2) if u != v)
            if directed else tuple(combinations(range(n), 2)))


def cases():
    for directed in (True, False):
        for n in range(4):
            yield from ((n, directed, mask) for mask in range(1 << len(pairs(n, directed))))
        edges = pairs(4, directed)
        chain = sum(1 << i for i, (u, v) in enumerate(edges) if v == u + 1)
        yield from ((4, directed, mask) for mask in (0, (1 << len(edges)) - 1, chain, chain // 2))


def check_profile(row, key, problem, reduction, source_models, stats):
    target = reduction.target
    assert (row['target_n'], row['target_directed'], row['target_edges']) == (
        target.nvertices, target.directed, [list(e) for e in target.edges]), key
    assert target.size == reduction.predicted_size
    forward = []
    for source in source_models:
        mapped = reduction.encode(source)
        inverse = reduction.decode(mapped)
        assert target.accepts(mapped) and inverse == source
        forward.append([list(source), list(mapped), list(inverse)])
    backward = []
    for witness in brute_cycles(target):
        src = reduction.decode(witness)
        inverse = reduction.encode(src)
        assert problem.accepts(src) and inverse == witness
        backward.append([list(witness), list(src), list(inverse)])
    assert sorted(row['source']) == sorted(forward), key
    assert sorted(row['target']) == sorted(backward), key
    assert len(forward) == len(backward)
    stats['profiles'] += 1
    n = problem.graph.nvertices
    stats['source_worlds'] += n**n
    stats['target_worlds'] += target.nvertices**target.nvertices
    stats['witness_pairs'] += len(forward)
    stats['false_profiles'] += not forward


def check(output):
    expected_cases = set(cases())
    checked = set()
    fixed = dict(profiles=0, source_worlds=0, target_worlds=0, witness_pairs=0, false_profiles=0)
    selected = dict(fixed, smaller_profiles=0, smaller_positive_profiles=0)
    for line in output.splitlines():
        row = json.loads(line)
        n, directed, mask = key = row['n'], row['directed'], row['mask']
        assert key in expected_cases and key not in checked, key
        checked.add(key)
        edges = tuple(e for i, e in enumerate(pairs(n, directed)) if mask & (1 << i))
        problem = HamiltonianPath(Graph(n, edges, directed))
        reference = path_to_cycle(problem)
        compact = build_reduction('RB01-dhp' if directed else 'RB01-uhp', problem)
        assert compact.metadata['endpoint_sensitive']
        source_models = tuple(brute_paths(problem))
        check_profile(row['fixed'], key, problem, reference, source_models, fixed)
        check_profile(row['selected'], key, problem, compact, source_models, selected)
        assert reference.target.nvertices == compact.target.nvertices
        assert set(compact.target.edges) <= set(reference.target.edges)
        improved = len(compact.target.edges) < len(reference.target.edges)
        selected['smaller_profiles'] += improved
        selected['smaller_positive_profiles'] += improved and bool(source_models)
    assert checked == expected_cases
    return fixed, selected
