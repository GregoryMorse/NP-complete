"""Check complete model fibers and size formulas for the two-axis encoder."""

from itertools import product
from math import isqrt

from np.classic import ExactCover
from np.optimality.memory import limit_memory, peak_memory
from np.research.exact_cover_columns.check import assignments, covers, incidence_cases
from np.research.exact_cover_columns.onehot_product import (
    Cost, block, choices, cover_to_cnf, product_cost, sequential_cost,
)
from np.solvers import models


def size(formula, d):
    return Cost(formula.nvars - d, formula.size.clauses, formula.size.literals)


def check_block(d, shape, full):
    built = block(d, shape)
    formula = built.cnf
    expected_size = sequential_cost(d) if shape is None else product_cost(d, *shape)
    assert formula.is_3cnf and size(formula, d) == expected_size
    admitted = set()
    for i in range(d):
        source = tuple(j == i for j in range(d))
        target = built.extend(source)
        assert formula.accepts(target) and target[:d] == source
        admitted.add(target)
    if full:
        observed = {w for w in assignments(formula.nvars) if formula.accepts(w)}
    else:
        observed = set(models(formula))
    assert observed == admitted
    return 1 << formula.nvars if full else len(observed)


def check_shape_frontier():
    for d in range(1, 129):
        simple = sequential_cost(d)
        costs = {simple, *(product_cost(d, r, c) for r in range(1, d + 1) for c in range(r, d + 1) if r * c >= d)}
        assert set(choices(d)) == {a for a in costs if not any(b.dominates(a) for b in costs)}


def check_strict_improvement():
    def smaller(size, reference):
        return (size.helpers < reference.helpers and size.clauses < reference.clauses
                and size.literals < reference.literals)

    below = tuple(d for d in range(75) if any(smaller(c, sequential_cost(d)) for c in choices(d)))
    assert below == (64, 69, 70, 71, 72)
    ranges = ((75, 77, 7, 11), (78, 80, 8, 10), (81, 81, 9, 9),
              (82, 84, 7, 12), (85, 90, 9, 10), (91, 99, 9, 11))
    assert tuple(d for lo, hi, _, _ in ranges for d in range(lo, hi + 1)) == tuple(range(75, 100))
    for lo, hi, r, c in ranges:
        assert hi <= r * c and smaller(product_cost(lo, r, c), sequential_cost(lo))
    for d in range(100, 10001):
        a = isqrt(d)
        b = (d + a - 1) // a
        assert smaller(product_cost(d, a, b), sequential_cost(d))
    return below


def check_cover(cover, full):
    mapped = cover_to_cnf(cover)
    expected = set(covers(cover))
    for a in expected:
        w = mapped.encode(a)
        assert mapped.target.accepts(w) and mapped.decode(w) == a
    if full:
        found = {w for w in assignments(mapped.target.nvars) if mapped.target.accepts(w)}
    else:
        found = set(models(mapped.target))
    assert found == {mapped.encode(w) for w in expected}
    for b in found:
        w = mapped.decode(b)
        assert cover.accepts(w) and mapped.encode(w) == b
    return len(found)


def main():
    limit_memory(90)
    profiles = exhaustive = 0
    for d in range(5):
        shapes = [None, *((r, c) for r, c in product(range(1, 4), repeat=2) if r * c >= d)]
        for shape in shapes:
            exhaustive += check_block(d, shape, True)
            profiles += 1
    assert product_cost(64, 8, 8).dominates(sequential_cost(64))
    for d in (7, 15, 31, 63, 64, 65, 100, 144):
        for shapes in choices(d).values():
            for shape in shapes:
                check_block(d, shape, False)
                profiles += 1
    check_shape_frontier()
    early_strict = check_strict_improvement()
    total = accepted = 0
    for cover in incidence_cases():
        accepted += check_cover(cover, True)
        total += 1
    heavy_overlap = ExactCover(2, ((0, 1), (0,)) + ((0, 1),) * 62 + ((1,), ()))
    assert check_cover(heavy_overlap, False) == 128
    print(dict(local_profiles=profiles, complete_local_masks=exhaustive, shape_frontiers=128,
               complete_incidence_profiles=total, complete_incidence_witnesses=accepted,
               heavy_overlap_witnesses=128, improvement_d64=product_cost(64, 8, 8),
               strict_improvement_below_75=early_strict, peak_bytes=peak_memory()))


if __name__ == '__main__':
    main()
