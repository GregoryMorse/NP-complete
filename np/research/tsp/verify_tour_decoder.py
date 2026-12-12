"""Audit the TSP witness inverse and the synchronous reachability bound."""

from collections import Counter
from itertools import combinations
import json
from pathlib import Path

from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build
from np.research.tsp.verify_sorted_tour import inventory
from np.solvers import models, solve
from np.tsp import TSP, tsp_to_cnf


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPT = 'results/tsp-tour-decoder-lean.json'
WITNESSES = tuple('NPFormal.'+name for name in (
    'DegreeTwoWalk.first_return', 'DegreeTwoTour.spans', 'DegreeTwoTour.rooted',
    'DegreeTwoTour.oriented', 'DegreeTwoTour.decode_edges', 'TourEdgeWitnesses.adj_on_index',
    'TourEdgeWitnesses.adj_encode', 'TourEdgeWitnesses.selected_cost',
    'TourEdgeWitnesses.masks_inverse', 'TourEdgeWitnesses.tours_inverse',
    'TourEdgeWitnesses.reduction',
))
REACHABILITY = ('NPFormal.BoundedFrontier.exact_at_bound', 'NPFormal.SmallDegreeTwo.connected')
DECLARATIONS = WITNESSES + REACHABILITY
INPUTS = ('research/tsp/verify_tour_decoder.py', 'research/tsp/verify_sorted_tour.py',
          'tsp.py', 'model.py', 'solvers.py')
LOCAL = ('long_walks', 'hamiltonian_cycle_paths', 'hamiltonian_cycle_destinations',
         'native_hamiltonian_paths', 'fixed_path_cycle', 'hamiltonian_ports')


def fixtures():
    for n in range(6):
        size = n*(n-1)//2
        yield n, 2, (1 << (2*size))-1, 3*n, range(1 << size)
    patterned = (0, 3, 5, 1, 4, 2)
    for n, cycles in (
        (6, (patterned,)), (6, ((0, 2, 4), (1, 3, 5))),
        (7, ((0, 4, 6), (1, 5, 2, 3))), (8, ((0, 7, 5, 3, 1, 2, 4, 6),)),
    ):
        chosen = {tuple(sorted((u, tour[(i+1) % len(tour)])))
                  for tour in cycles for i, u in enumerate(tour)}
        pairs = tuple(combinations(range(n), 2))
        seed = sum(((i*i+i+3) % 8) << (3*i) for i in range(len(pairs)))
        mask = sum(1 << i for i, edge in enumerate(pairs) if edge in chosen)
        cost = sum((seed >> (3*i)) % 8 for i, edge in enumerate(pairs) if edge in chosen)
        for budget in (cost-1, cost, 7*n):
            yield n, 3, seed, budget, (mask,)
        yield n, 3, seed, cost, (mask ^ 1,)


def check(profile, records, stats):
    n, b, seed, budget, masks = profile
    if n<3:
        weights = [[0 if u==v else seed for v in range(n)] for u in range(n)]
        source, tours = TSP(weights, budget, b, max(1, budget.bit_length())), ()
    else:
        source, tours = inventory(n, b, seed, budget)
    pairs = tuple(combinations(range(n), 2))
    accepted = {tuple(t['word']): t for t in tours if t['accepted']}
    circuits = [tsp_to_cnf(source, width_three=narrow, degree_encoding=kind)
                for narrow in (False, True) for kind in ('auto', 'direct', 'counter')]
    for mask, observed in zip(masks, records, strict=True):
        word = tuple(bool(mask & (1 << i)) for i in range(len(pairs)))
        adjacency = [set() for _ in range(n)]
        cost = 0
        for (u, v), on in zip(pairs, word, strict=True):
            if on:
                adjacency[u].add(v)
                adjacency[v].add(u)
                cost += source.weights[u][v]
        reached = {0} if n else set()
        pending = list(reached)
        while pending:
            for v in adjacency[pending.pop()]-reached:
                reached.add(v)
                pending.append(v)
        tour = accepted.get(word)
        degree_two = n>=3 and all(len(row)==2 for row in adjacency)
        connected = len(reached)==n
        assert bool(tour)==(degree_two and connected and cost<=budget)
        expected = None if tour is None else dict(tour=tour['tour'], reencoded=list(word), tour_cost=cost)
        assert observed==dict(n=n, bits=b, seed=seed, budget=budget, mask=mask, has_tour_order=n>=3,
                              degree=list(map(len, adjacency)), reachable=[u in reached for u in range(n)],
                              cost=cost, inverse=expected)
        stats['masks'] += 1
        stats['valid_inverse_masks'] += int(tour is not None)
        stats['disconnected_degree_two_masks'] += int(degree_two and not connected)
        stats['over_budget_tours'] += int(degree_two and connected and cost>budget)
        for r in circuits:
            if tour is not None:
                order = tuple(tour['tour'])
                model = r.encode(order)
                assert model[:len(word)]==word and r.decode(model)==order and r.target.accepts(model)
                stats['production_inverse_checks'] += 1
            if n>=6:
                units = tuple((i+1 if on else -i-1,) for i, on in enumerate(word))
                prefix_target = CNF(r.target.nvars, r.target.clauses+units)
                assert (solve(prefix_target) is not None)==(tour is not None)
                stats['fixed_prefix_solver_checks'] += 1
    if n<=5:
        for r in circuits:
            observed = set(models(r.target))
            assert observed=={r.encode(tuple(t['tour'])) for t in accepted.values()}
            stats['complete_count_checks'] += 1
    stats['profiles'] += 1


def main():
    memory = limit_memory(1450)
    namespace = 'AuditedTourDecoder'
    program = f'import TourDecoderProbes\nnamespace {namespace}\nend {namespace}\n'
    prelude = f'import {namespace}\nopen NPFormal\n'
    profiles = list(fixtures())
    stats = Counter()
    with checked_build(ROOT, modules=('TourDecoderProbes',),
                       local_roots=(HERE, *(ROOT/'research'/name for name in LOCAL)),
                       inputs=INPUTS, receipts=('results/tsp-sorted-tour-lean.json',),
                       namespace=namespace, generated=program, declarations=DECLARATIONS) as (run, metadata):
        groups = []
        for n, b, seed, budget, masks in profiles:
            if isinstance(masks, range):
                groups.append(f'  TourDecoderProbes.replay {n} {b} {seed} {budget} {len(masks)} (by decide)')
            else:
                groups.extend(f'  TourDecoderProbes.single {n} {b} {seed} {budget} {mask} (by decide)'
                              for mask in masks)
        records = iter(run(prelude, groups, 4))
        for profile in profiles:
            check(profile, (next(records) for _ in profile[4]), stats)
        assert next(records, None) is None
    result = dict(successful=True, replay=dict(stats), memory=memory, peak_job_commit_bytes=peak_memory(),
                  **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(result['replay'], flush=True)


if __name__=='__main__':
    main()
