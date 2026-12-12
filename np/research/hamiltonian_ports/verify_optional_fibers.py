"""Audit optional detour counts, tags, layout bounds and both graph conventions."""

from collections import Counter
from itertools import combinations, product
import json
from math import comb

from np.formal.check_sat_subset_sum import bits
from np.graphs import cycles
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, identity, recover_count
from np.research.circuits.registered_sat_circuit import lean_cnf
from np.research.lean_checked_replay import checked_build
from .optional_fibers import OptionalPorts, block_factor, certified_factor, through_prefix, weight
from .terminal import TSP, TAILS, cycle_size
from .verify_registered_sat_suffixes import HERE, LOCAL, ROOT


RECEIPT = 'results/optional-hamiltonian-lean.json'
DECLARATIONS = tuple('NPFormal.' + name for name in (
    'OptionalTour.picks_unique', 'OptionalTour.determined', 'OptionalTour.read_matches',
    'OptionalTour.build_matches', 'OptionalTour.same_tour', 'OptionalTour.fiber',
    'OptionalTape.product_formula', 'OptionalTape.positive', 'OptionalTape.digits',
    'OptionalTape.projected', 'OptionalTape.fiber', 'OptionalCount.liveTags',
    'OptionalCount.tags', 'OptionalCount.total', 'OptionalCount.uniform',
    'OptionalCount.count', 'OptionalCount.exact', 'OptionalBlocks.source_mass',
    'OptionalBlocks.more', 'OptionalBlocks.pair_mass', 'OptionalBlocks.one_block',
    'OptionalBlocks.constant', 'OptionalBlocks.counted', 'OptionalRoutes.symmetric',
    'OptionalRoutes.countedVia', 'OptionalRoutes.directedVia', 'OptionalRoutes.symmetricVia',
    'OptionalRoutes.minimum', 'OptionalRoutes.saved',
))
INPUTS = (
    'research/hamiltonian_ports/optional_fibers.py', 'research/hamiltonian_ports/verify_optional_fibers.py',
    'research/hamiltonian_ports/verify_registered_sat_suffixes.py', 'research/hamiltonian_ports/terminal.py',
    'research/circuits/registered_sat_circuit.py', 'research/lean_route_build.py',
    'formal/check_sat_subset_sum.py', 'research/maxsat/clause_frontier.py', 'encodings/normalization.py',
    'hamiltonian.py', 'graphs.py', 'model.py', 'reductions.py', 'routing.py', 'tsp.py', 'rubin.py',
)
TERNARY = CNF(3, ((1, 2), (1, 3), (2, 3), (-1, -2, -3)))
XOR = CNF(2, ((1, 2), (-1, -2)))


def block(row):
    return (row, *((-a, -b) for a, b in combinations(row, 2)))


def fixtures():
    return (CNF(0, ()), CNF(0, ((),)), CNF(2, ((), (1,))), CNF(2, ()), CNF(2, ((-1,),)),
            CNF(1, ((1,), (-1,))), CNF(1, ((1, -1),)), CNF(1, ((1, 1, -1),)),
            CNF(1, ((1, 1), (1, 1))), CNF(2, ((1, 2),)), XOR, TERNARY,
            CNF(2, ((2, -1, 2, -1), (1, -2))), CNF(3, ((-3, 1, -2), (2, 1))))


def inventory(p, undirected, stats, replay=None):
    codec = OptionalPorts(p, undirected=undirected, source_id='3sat' if p.is_3cnf else 'sat')
    route = codec.route
    assert route.target.size == route.predicted_size == cycle_size(p, undirected=undirected, plan='optional')
    worlds = [bits(i, p.nvars) for i in range(1 << p.nvars)]
    counts = [weight(p, w) for w in worlds]
    targets = set(cycles(route.target))
    expected = {w: q for w, q in zip(worlds, counts) if p.accepts(w)}
    assert Counter(route.decode(y) for y in targets) == expected
    assert sum(counts) == len(targets)
    q = certified_factor(p)
    assert (q is None) == (len(set(expected.values())) > 1)
    if q is None:
        try:
            codec.counted()
        except ValueError:
            pass
        else:
            raise AssertionError('exported nonuniform fibers')
        stats['nonuniform'] += 1
    else:
        counted = codec.counted()
        assert count_factor(counted) == q and recover_count(counted, len(targets)) == len(expected)
        assert not expected or set(expected.values()) == {q}
        stats['strict_positive' if q > 1 else 'exact_positive'] += bool(expected)
    pairs = []
    images = set()
    for i, (w, n) in enumerate(zip(worlds, counts)):
        for t in range(n):
            y = codec.encode(w, t)
            assert y not in images and codec.decode(y) == (w, t)
            images.add(y)
            if replay is not None and route.target.nvertices <= (42 if p.nvars == 1 else 24):
                pairs.append([i, t, list(y), i, t])
    assert images == targets
    stats['inventories'] += 1
    stats['cycles'] += len(targets)
    stats['largest_order'] = max(stats['largest_order'], route.target.nvertices)
    if replay is not None:
        assert replay == {'counts': counts, 'pairs': pairs}, (p, undirected)
        stats['lean_assignments'] += len(counts)
        stats['lean_tags'] += len(pairs)


def signed_cube():
    rows = tuple(product((1, -1), (2, -2), (3, -3)))
    for mask in range(256):
        yield CNF(3, tuple(row for i, row in enumerate(rows) if mask & (1 << i)))


def check_blocks(stats):
    for k in range(1, 13):
        row = tuple(i if i % 2 else -i for i in range(1, k+1))
        p = CNF(k, block(row))
        q = 2 ** comb(k-1, 2)
        assert block_factor(p) == certified_factor(p) == q
        for word in product((False, True), repeat=k):
            assert weight(p, word) == (q if p.accepts(word) else 0)
            stats['block_words'] += 1
    # The long rows overlap in variables and use two separate copies of one exclusion.
    overlap = CNF(4, block((1, 2, 3)) + block((1, 2, 4)))
    assert block_factor(overlap) == 4
    for d in (False, True):
        for p in (overlap, CNF(4, block((1, -2, 3, 4)))):
            inventory(p, d, stats)


def check_suffixes(stats):
    for p, q in ((XOR, 1), (TERNARY, 2)):
        for endpoint, metric in [*((k, False) for k in TAILS), (TSP, True)]:
            route = through_prefix(identity(p), endpoint, metric=metric)
            assert count_factor(route) == q and route.predicted_size == route.target.size
            for w in product((False, True), repeat=p.nvars):
                if p.accepts(w):
                    for tag in range(q):
                        y = encode_with_tag(route, w, tag)
                        assert decode_with_tag(route, y) == (w, tag)
                        stats['suffix_round_trips'] += 1


def main():
    memory = limit_memory(1450)
    stats = Counter()
    name = 'AuditedOptionalPorts'
    with checked_build(ROOT, modules=('OptionalProbes',), inputs=INPUTS,
                       receipts=('results/terminal-hamiltonian-lean.json', 'results/sat-hamiltonian-lean.json'),
                       local_roots=(HERE, *(ROOT/'research'/d for d in (*LOCAL, 'mixed_radix', 'long_walks'))),
                       namespace=name, generated='import OptionalProbes\n',
                       declarations=DECLARATIONS) as (replay, metadata):
        samples = fixtures()
        calls = [f'  OptionalProbes.run "p{i}" ({lean_cnf(p)})' for i, p in enumerate(samples)]
        results = replay(f'import {name}\nopen NPFormal', calls, 4)
        for p, observed in zip(samples, results, strict=True):
            for d, record in zip((False, True), observed, strict=True):
                inventory(p, d, stats, record)
        check_blocks(stats)
        check_suffixes(stats)
        cube = Counter()
        for d in (False, True):
            for p in signed_cube():
                inventory(p, d, cube)
        assert (cube['inventories'], cube['cycles'], cube['nonuniform']) == (512, 13824, 384)
    report = dict(successful=True, scope='Raw numbered optional SAT ports in both cycle domains. '
                  'Uniform recovery is conditional on constant products on the actual tape. '
                  'Layout comparisons fix the exact prefix, admissible rows and specified suffix. '
                  'Python correspondence is finite. Lean witness replay is capped at 24 vertices, '
                  'extended to 42 for single-variable inputs.',
                  replay=dict(stats), signed_cube=dict(cube),
                  memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(dict(stats), dict(cube), flush=True)


if __name__ == '__main__':
    main()
