"""Exhaust small retained one-hot blocks by their possible extension words."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement

from np.classic import ExactCover
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction
from np.research.exact_cover_columns.onehot_product import sequential_cost


def positions(mask):
    while mask:
        next_bit = mask & -mask
        yield next_bit.bit_length() - 1
        mask ^= next_bit


def clause_masks(n, width):
    for size in range(1, width + 1):
        for coords in combinations(range(n), size):
            fixed = sum(1 << i for i in coords)
            for negative in range(1 << size):
                pattern = sum(1 << i for j, i in enumerate(coords) if negative & (1 << j))
                rejects = sum(1 << v for v in range(1 << n) if v & fixed == pattern)
                names = tuple(-(i + 1) if pattern & (1 << i) else i + 1 for i in coords)
                yield size, rejects, names


def min_cnf(n, clauses, allowed):
    rejected = ((1 << (1 << n)) - 1) ^ allowed
    candidates = []
    union = 0
    for size, excludes, row in clauses:
        if excludes & allowed or any(excludes & prior == excludes for _, prior, _ in candidates):
            continue
        candidates.append((size, excludes, row))
        union |= excludes
    if union != rejected:
        return ()

    tests = sorted({sum(1 << i for i, (_, mask, _) in enumerate(candidates) if mask & (1 << w))
                    for w in positions(rejected)}, key=int.bit_count)
    minimal_tests = []
    for test in tests:
        if all(test & other != other for other in minimal_tests):
            minimal_tests.append(test)
    cover = [sum(1 << i for i, mask in enumerate(minimal_tests) if mask & (1 << j))
             for j in range(len(candidates))]

    @lru_cache(maxsize=12000)
    def solve(remaining):
        if remaining == 0:
            return ((0, 0, ()),)
        first = (remaining & -remaining).bit_length() - 1
        fronts = {}
        for j in positions(minimal_tests[first]):
            for count, weight, taken in solve(remaining & ~cover[j]):
                key = count + 1
                total = weight + candidates[j][0]
                if key not in fronts or total < fronts[key][0]:
                    fronts[key] = total, (j, *taken)
        return frontier(fronts)

    found = solve((1 << len(minimal_tests)) - 1)
    return tuple((m, literals, tuple(candidates[j][2] for j in taken)) for m, literals, taken in found)


def frontier(rows):
    lowest = float('inf')
    best = []
    for m, (literals, data) in sorted(rows.items()):
        if literals < lowest:
            lowest = literals
            best.append((m, literals, data))
    return tuple(best)


def from_fibers(d, fibers):
    return sum(1 << ((1 << i) + (z << d)) for i, labels in enumerate(fibers) for z in positions(labels))


def zero_covered(d, h, fibers):
    """Every zero word needs a projected clause using only positive retained literals."""
    for z in range(1 << h):
        for stop in range(min(h, 3) + 1):
            for coords in combinations(range(h), stop):
                fixed = sum(1 << i for i in coords)
                possible = sum(1 << y for y in range(1 << h) if y & fixed == z & fixed)
                if sum(bool(possible & labels) for labels in fibers) <= 3 - stop:
                    break
            else:
                continue
            break
        else:
            return False
    return True


def solve_profile(d, h, mode):
    n = d + h
    values = tuple(mask for mask in range(1, 1 << (1 << h)) if not mode or mask.bit_count() == mode)
    palette = tuple(clause_masks(n, 3))
    survived, realized = 0, 0
    results = {}
    for fibers in combinations_with_replacement(values, d):
        if not zero_covered(d, h, fibers):
            continue
        survived += 1
        allowed = from_fibers(d, fibers)
        solution = min_cnf(n, palette, allowed)
        realized += bool(solution)
        for m, literals, rows in solution:
            if m not in results or literals < results[m][0]:
                results[m] = literals, (fibers, rows)
    return survived, realized, frontier(results)


def zero_boundary(d, h):
    labels = tuple(1 << i for i in range(1 << h))
    exact = [r for r in combinations_with_replacement(labels, d) if zero_covered(d, h, r)]
    extra = {tuple(sorted((*r[:i], mask | tag, *r[i + 1:])))
             for r in exact for i, mask in enumerate(r) for tag in labels if tag != mask}
    assert not any(zero_covered(d, h, r) for r in extra)
    assert not any(zero_covered(d + 1, h, r) for r in combinations_with_replacement(labels, d + 1))
    return len(exact), len(extra)


def full_words(n):
    for mask in range(1 << n):
        yield mask, tuple(bool(mask & (1 << i)) for i in range(n))


def verify_witness_table(d, h, expected, result, factor):
    assert len(result) == 1
    m, literals, (labels, rows) = result[0]
    assert (m, literals) == expected
    sample = CNF(d + h, rows, 3)
    assert sample.size.clauses == m and sample.size.literals == literals
    accepted = {i for i, w in full_words(d + h) if sample.accepts(w)}
    assert accepted == set(positions(from_fibers(d, labels)))
    assert Counter(w & ((1 << d) - 1) for w in accepted) == {1 << i: factor for i in range(d)}
    assert len(accepted) == d * factor
    if factor > 1:
        assert len(accepted) > d


def check_registered(d):
    r = build_reduction('X02-3sat', ExactCover(1, ((0,),) * d))
    target = r.target
    cost = sequential_cost(d)
    assert (target.nvars - d, target.size.clauses, target.size.literals) == (cost.helpers, cost.clauses, cost.literals)
    observed = [word for _, word in full_words(target.nvars) if target.accepts(word)]
    assert len(observed) == d and len({r.decode(word) for word in observed}) == d
    assert all(r.encode(r.decode(word)) == word for word in observed)
    return cost.clauses, cost.literals


def main():
    limit_memory(90)
    for h in range(4):
        d = h + 3
        exact, extras = zero_boundary(d, h)
        admissible, realized, result = solve_profile(d, h, 1)
        assert admissible == exact == realized
        verify_witness_table(d, h, check_registered(d), result, 1)
        print(f'frequency={d} helpers={h} exact patterns={exact} single-extra probes={extras} '
              f'frontier={[(m, l) for m, l, _ in result]}', flush=True)
    admissible, realized, result = solve_profile(4, 2, 2)
    assert admissible == realized == 2
    verify_witness_table(4, 2, (8, 18), result, 2)
    print('frequency=4 helpers=2 factor=2 frontier=[(8, 18)]', flush=True)
    print('Peak bytes', peak_memory(), flush=True)


if __name__ == '__main__':
    main()
