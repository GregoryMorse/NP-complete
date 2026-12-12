"""Audit same-label Hamiltonian arc support and the registered compact H07 branches."""

from hashlib import sha256
from itertools import combinations
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from np.counting_contracts import registry_factor
from np.formulas import entry_for_reduction, evaluate_formula, formula_spec, predict_parameters
from np.graphs import Graph, brute_cycles
from np.hamiltonian import undirected_to_directed, undirected_to_directed_bijective
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag
from np.registry import registry
from np.research.graph_deletion.lean_replay import AXIOMS, DECLARATIONS, FORBIDDEN
from np.research.graph_deletion.verify_fan import compile_proof_closure, local_proof_closure

from .classify_pair_local import checked_census


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULES = (
    'FiniteCardinality', 'SupportedArcs', 'PairLocalBidirection', 'IntersectingArcs',
    'HamiltonianPrefix', 'HamiltonianRing', 'HamiltonianTriple', 'PairLocalDecision',
    'OrbitSelection', 'PairLocalExact', 'PairLocalTriangle', 'PairLocalSizes',
    'AnchorArcMask', 'DegreeTwoHamiltonian', 'DegreeThreeHamiltonian', 'H07Frontend',
    'DegreeTwoMinimum', 'AnchorPairContracts', 'AnchorPairSizes', 'AnchorPairProbes', 'AnchorPairCounts',
)
FIXTURE = 'SupportFixtures'


def edge_sets(order):
    pairs = tuple(combinations(range(order), 2))
    for mask in range(1 << len(pairs)):
        yield mask, tuple(pair for i, pair in enumerate(pairs) if mask & (1 << i))


def arc_set(cycle):
    return set(zip(cycle, cycle[1:] + cycle[:1], strict=True))


def prune_summary(arcs, traversals, support):
    arc_ids = {pair: 1 << i for i, pair in enumerate(arcs)}
    masks = [sum(arc_ids[pair] for pair in walk) for walk in traversals]
    needed = sum(arc_ids[pair] for pair in support)
    candidates = 1 << len(arcs)
    kept = 0
    smallest = len(arcs) + 1
    for mask in range(candidates):
        survivors = sum(walk & mask == walk for walk in masks)
        if survivors == len(masks):
            kept += 1
            smallest = min(smallest, mask.bit_count())
            assert mask & needed == needed
        else:
            assert mask & needed != needed
    assert smallest == len(support)
    return [candidates, kept, 0]


def replay_triangle(row, g, source_cycles, exact):
    removed = {(1, 0), (2, 1), (0, 2)}
    arcs = {arc for u, v in g.edges for arc in ((u, v), (v, u))}
    target = Graph(g.nvertices, tuple(arcs - removed), directed=True)
    retained = tuple(brute_cycles(target))
    assert tuple(map(tuple, row['arcs'])) == target.edges
    assert row['cut'] == len(removed & arcs)
    assert len(target.edges) == 2*len(g.edges) - row['cut']
    assert len(row['cycles']) == len(retained)
    assert set(map(tuple, row['cycles'])) == set(retained)

    def visit(items):
        return {tuple(map(tuple, record)) for record in items}

    if not exact:
        assert len(source_cycles) == 1 and len(retained) == 2
        assert row['forward'] == row['backward'] == []
        return (0, 0)
    assert len(retained) == len(source_cycles)
    targets = set(retained)
    pairs = []
    for order in source_cycles:
        reverse = order[:1] + order[:0:-1]
        assert (order in targets) != (reverse in targets)
        pairs.append((order, order if order in targets else reverse))
    assert len(row['forward']) == len(pairs) == len(row['backward'])
    assert visit(row['forward']) == {(p, q, p) for p, q in pairs}
    assert visit(row['backward']) == {(q, p, q) for p, q in pairs}
    return (len(pairs), sum(p != q for p, q in pairs))


def replay_low_degree(row, graph, source_cycles, checks):
    n = graph.nvertices
    degrees = tuple(map(len, graph.adjacency))
    anchor = min(range(n), key=lambda vertex: (degrees[vertex], vertex)) if n else None
    degree = degrees[anchor] if n else 0
    assert row['anchor'] == ([] if anchor is None else [anchor, degree])
    emitted = row['result']
    if n >= 3 and degree >= 4:
        assert emitted is None
        checks['low_degree_dense_deferred'] += 1
        return

    result = undirected_to_directed_bijective(graph)
    target = result.target
    assert result.id == 'H07' and count_factor(result) == 1
    assert result.metadata['anchor'] == anchor and result.metadata['degree'] == degree
    assert result.predicted_size == target.size
    entry = entry_for_reduction(result)
    assert target.parameters == predict_parameters(entry, graph)
    assert target.parameters == evaluate_formula(formula_spec(entry), entry, graph)
    assert (emitted['size'], tuple(map(tuple, emitted['arcs']))) == (target.nvertices, target.edges)
    if n < 3 or degree < 2:
        assert target.nvertices == 0 and not target.edges and not source_cycles and not emitted['trips']
        checks['low_degree_empty'] += 1
        return

    assert target.nvertices == n and len(target.edges) == 2 * len(graph.edges) - 2
    target_cycles = tuple(brute_cycles(target))
    assert len(source_cycles) == len(target_cycles)
    assert len(emitted['trips']) == len(source_cycles)
    assert {tuple(row[0]) for row in emitted['trips']} == set(source_cycles)
    assert {tuple(row[1]) for row in emitted['trips']} == set(target_cycles)
    for words in emitted['trips']:
        p, q, back, again = map(tuple, words)
        assert p == back == result.decode(q)
        assert q == again == result.encode(p)
        checks['low_degree_reversed_choices'] += p != q
    checks['low_degree_compact'] += 1
    checks['low_degree_positive'] += bool(source_cycles)
    checks['low_degree_nonzero_anchor'] += anchor != 0
    checks['low_degree_round_trips'] += len(source_cycles)
    if degree == 3:
        checks['degree_three_compact'] += 1
        checks['degree_three_positive'] += bool(source_cycles)
        checks['degree_three_nonzero_anchor'] += anchor != 0
        checks['degree_three_round_trips'] += len(source_cycles)

    original = {(u, v) for edge in graph.edges for u, v in (edge, edge[::-1])}
    incident = tuple(sorted(arc for arc in original if anchor in arc))
    unchanged = original.difference(incident)
    assert len(incident) == 2 * degree
    neighbors = graph.adjacency[anchor]
    pairs = tuple(combinations(neighbors, 2))
    assert result.metadata['pairs'] == pairs
    assert set(target.edges) == original - {(neighbors[0], anchor), (anchor, neighbors[-1])}
    counts_by_size = []
    pair_size_profiles = []
    for mask in range(1 << len(incident)):
        selected = {arc for index, arc in enumerate(incident) if mask & (1 << index)}
        arcs = unchanged | selected
        candidate = Graph(n, tuple(arcs), directed=True)
        counts_by_size.append((len(arcs), len(tuple(brute_cycles(candidate)))))
        if degree == 3:
            orientations = [int((anchor, u) in arcs and (v, anchor) in arcs)
                            + int((anchor, v) in arcs and (u, anchor) in arcs) for u, v in pairs]
            pair_size_profiles.append((len(arcs), orientations))
    checks['low_degree_incident_candidates'] += len(counts_by_size)
    if degree == 3:
        assert min(size for size, data in pair_size_profiles if all(data)) == len(target.edges)
        assert min(size for size, data in pair_size_profiles if set(data) == {1}) == len(target.edges)
        assert [size for size, data in pair_size_profiles if set(data) == {2}] == [2 * len(graph.edges)]
        checks['degree_three_pair_masks'] += len(pair_size_profiles)
    if source_cycles and degree == 2:
        count = len(source_cycles)
        assert min(size for size, accepted in counts_by_size if accepted) == len(target.edges)
        assert min(size for size, accepted in counts_by_size if accepted == count) == len(target.edges)
        assert [(size, accepted) for size, accepted in counts_by_size
                if accepted > count and accepted % count == 0] == [(2 * len(graph.edges), 2 * count)]
    elif not source_cycles:
        assert all(not accepted for _, accepted in counts_by_size)


def replay_pair_probes(lines, checks):
    for n in range(3, 7):
        anchor = n - 1
        for degree in range(2, n):
            neighbors = tuple(range(degree))
            for u, v in combinations(neighbors, 2):
                row = json.loads(next(lines))
                assert (row['n'], row['anchor'], tuple(row['neighbors']), row['pair']) == (n, anchor, neighbors, [u, v])
                arcs = set(map(tuple, row['arcs']))
                assert arcs == {(y, x) for x, y in arcs}
                assert len(arcs) == len(row['arcs']) and all(x != y for x, y in arcs)
                source = Graph(n, tuple((x, y) for x, y in arcs if x < y), directed=False)
                assert source.adjacency[anchor] == neighbors
                witnesses = tuple(brute_cycles(source))
                assert len(witnesses) == 1
                word = witnesses[0]
                i = word.index(anchor)
                assert {word[i-1], word[(i+1) % n]} == {u, v}

                incident = tuple(sorted(arc for arc in arcs if anchor in arc))
                unchanged = arcs.difference(incident)
                tallies = set()
                for mask in range(1 << len(incident)):
                    kept = {arc for k, arc in enumerate(incident) if mask & (1 << k)}
                    target = Graph(n, tuple(unchanged | kept), directed=True)
                    expected = (int((anchor, u) in kept and (v, anchor) in kept)
                                + int((anchor, v) in kept and (u, anchor) in kept))
                    assert len(tuple(brute_cycles(target))) == expected
                    tallies.add(expected)
                    checks['single_pair_target_masks'] += 1
                assert tallies == {0, 1, 2}
                checks['single_pair_graphs'] += 1


def replay(output):
    entry = next(row for row in registry()['implementations'] if row['id'] == 'H04D')
    lines = iter(output.splitlines())
    checks = dict(source_graphs=0, small_empty_targets=0, factor_two_positive=0,
                  tagged_round_trips=0, strictly_smaller_support=0, positive_support_savings=0,
                  candidate_prunings=0, count_preserving_prunings=0, triangle_exact_graphs=0,
                  triangle_exact_round_trips=0, triangle_reversed_choices=0, triangle_order_six_control=0,
                  low_degree_empty=0, low_degree_dense_deferred=0, low_degree_compact=0, low_degree_positive=0,
                  low_degree_nonzero_anchor=0, low_degree_round_trips=0, low_degree_reversed_choices=0,
                  low_degree_incident_candidates=0, degree_three_compact=0, degree_three_positive=0,
                  degree_three_nonzero_anchor=0, degree_three_round_trips=0, degree_three_pair_masks=0,
                  single_pair_graphs=0, single_pair_target_masks=0)
    for n in range(6):
        for mask, edges in edge_sets(n):
            g = Graph(n, edges, directed=False)
            result = undirected_to_directed(g)
            assert result.id == 'H04D'
            assert count_factor(result) == registry_factor(entry, g) == 2
            target = result.target
            source_cycles, target_cycles = tuple(brute_cycles(g)), tuple(brute_cycles(target))
            assert len(target_cycles) == 2 * len(source_cycles)
            walk_arcs = [arc_set(word) for word in target_cycles]
            support = set().union(*walk_arcs)
            assert {(v, u) for u, v in support} == support
            if n < 3:
                assert target.nvertices == 0 and not target.edges and not target_cycles
                checks['small_empty_targets'] += 1
            else:
                assert target.nvertices == n and len(target.edges) == 2 * len(edges)
                near = Graph(n, tuple(support), directed=True)
                assert tuple(brute_cycles(near)) == target_cycles
                if len(support) < len(target.edges):
                    checks['strictly_smaller_support'] += 1
                    checks['positive_support_savings'] += bool(target_cycles)
            if source_cycles:
                checks['factor_two_positive'] += 1
                assert len(target_cycles) > len(source_cycles)
            for w in target_cycles:
                source, tag = decode_with_tag(result, w)
                assert source in source_cycles and tag in (0, 1)
                assert encode_with_tag(result, source, tag) == w
                checks['tagged_round_trips'] += 1
            checks['source_graphs'] += 1

            row = json.loads(next(lines))
            assert (row['n'], row['mask'], row['size']) == (n, mask, target.nvertices)
            assert tuple(map(tuple, row['arcs'])) == target.edges
            assert tuple(map(tuple, row['support'])) == tuple(sorted(support))
            assert set(map(tuple, row['cycles'])) == set(target_cycles)
            assert len(row['cycles']) == len(target_cycles)
            assert row['prunedCycles'] == row['cycles']
            replay_low_degree(row['lowDegree'], g, source_cycles, checks)
            if n >= 3:
                trips, flips = replay_triangle(row['triangle'], g, source_cycles, exact=True)
                checks['triangle_exact_graphs'] += 1
                checks['triangle_exact_round_trips'] += trips
                checks['triangle_reversed_choices'] += flips
            if 3 <= n <= 4:
                summary = prune_summary(target.edges, walk_arcs, support)
                assert row['prunings'] == summary
                checks['candidate_prunings'] += summary[0]
                checks['count_preserving_prunings'] += summary[1]
            else:
                assert not row['prunings']

    boundary = json.loads(next(lines))
    assert (boundary['n'], boundary['mask'], boundary['size']) == (6, 3284, 6)
    graph = Graph(6, ((0,3),(0,5),(1,3),(1,4),(2,4),(2,5)), directed=False)
    replay_triangle(boundary['triangle'], graph, tuple(brute_cycles(graph)), exact=False)
    replay_low_degree(boundary['lowDegree'], graph, tuple(brute_cycles(graph)), checks)
    checks['triangle_order_six_control'] += 1
    for n, mask in ((6, 32671), (8, 264249735)):
        row = json.loads(next(lines))
        assert (row['n'], row['mask']) == (n, mask)
        edges = tuple(edge for i, edge in enumerate(combinations(range(n), 2)) if mask & (1 << i))
        g = Graph(n, edges, directed=False)
        source = tuple(brute_cycles(g))
        assert bool(source) == (n == 6)
        assert min(map(len, g.adjacency)) == 3
        replay_low_degree(row['lowDegree'], g, source, checks)
    assert checks['triangle_reversed_choices'] > 0
    replay_pair_probes(lines, checks)
    assert next(lines, None) is None
    assert checks['factor_two_positive'] and checks['positive_support_savings']
    assert checks['low_degree_empty'] and checks['low_degree_dense_deferred'] and checks['low_degree_positive']
    assert checks['low_degree_nonzero_anchor'] and checks['low_degree_reversed_choices']
    assert 0 < checks['degree_three_positive'] < checks['degree_three_compact']
    assert checks['degree_three_nonzero_anchor'] and checks['degree_three_round_trips']
    return checks


def main():
    memory = limit_memory(1140)
    formal = ROOT / 'formal'
    pin = formal / 'lean-toolchain'
    version = pin.read_text(encoding='utf-8').strip()
    release = version.replace('/', '--').replace(':', '---')
    cached = formal / '.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME', cached if cached.is_dir() else Path.home() / '.elan'))
    executable = elan / 'toolchains' / release / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')

    roots = (HERE, formal, formal / 'vendor/palomar')
    closure = local_proof_closure((*MODULES, FIXTURE), roots)
    tracked = tuple(path for _, path in closure) + (
        Path(__file__), HERE / 'classify_pair_local.py', pin, ROOT / 'graphs.py', ROOT / 'hamiltonian.py', ROOT / 'reductions.py',
        ROOT / 'counting_contracts.py', ROOT / 'registry.py', ROOT / 'reductions.json', ROOT / 'formulas.py',
        ROOT / 'optimality/memory.py', ROOT / 'research/graph_deletion/lean_replay.py',
        ROOT / 'research/graph_deletion/verify_fan.py',
    )

    def hashes():
        return {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in tracked}

    snapshot = hashes()
    declarations = []
    for module in (*MODULES, FIXTURE):
        source = (HERE / f'{module}.lean').read_text(encoding='utf-8')
        assert not FORBIDDEN.search(source), module
        if module != FIXTURE:
            declarations.extend(f'NPFormal.{module}.{name}' for name in DECLARATIONS.findall(source))
    scratch = ROOT / 'tmp'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix='h04d-support-audit-', dir=scratch) as name:
        work = Path(name)
        print(f'Building {len(closure)} Lean modules from the source closure.', flush=True)
        compile_proof_closure(executable, work, closure)
        env = dict(os.environ, LEAN_PATH=str(work))

        def lean(*args):
            result = subprocess.run([str(executable), '-j', '1', '-s', '8192', *args], cwd=work, env=env,
                                    capture_output=True, encoding='utf-8', timeout=180, check=False)
            if result.returncode:
                raise RuntimeError(result.stdout + result.stderr)
            return result.stdout

        audit = work / 'SupportAudit.lean'
        audit.write_text(''.join(f'import {module}\n' for module in MODULES) +
                         ''.join(f'#print axioms {name}\n' for name in declarations), encoding='utf-8')
        rows = AXIOMS.findall(lean(audit.name))
        axioms = {name: sorted(a.strip() for a in raw.split(',') if a.strip()) for name, raw in rows}
        assert len(declarations) == len(rows) == len(axioms) and set(declarations) == set(axioms)
        assert all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in axioms.values())
        print('Replaying the complete small graph and pruning inventories.', flush=True)
        fixture = work / f'{FIXTURE}.lean'
        fixture.write_bytes((HERE / fixture.name).read_bytes())
        comparison = replay(lean('--run', fixture.name))

    small_contracts = checked_census()
    assert hashes() == snapshot
    peak = peak_memory()
    receipt = dict(successful=True, toolchain=version, audited_declarations=axioms, replay=comparison,
                   bounded_pair_local_census=small_contracts, sha256=snapshot, memory=memory, peak_job_commit_bytes=peak)
    path = ROOT / 'results/hamiltonian-arc-support-lean.json'
    path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n', encoding='utf-8', newline='\n')
    print(f'{len(axioms)} declarations checked. Replay {comparison}. Peak commit {peak} bytes.')


if __name__ == '__main__':
    main()
