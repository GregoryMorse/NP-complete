"""Finite checks of the row label split and product-refinement charges."""

from collections import Counter
from itertools import permutations, product
from math import factorial, isclose, log2
from random import Random


def move(row, permutation):
    result = [None] * len(row)
    for position, color in zip(permutation, row, strict=True):
        result[position] = color
    return tuple(result)


def xor_sum(values):
    result = 0
    for value in values:
        result ^= value
    return result


def even(order):
    return sum(a > b for i, a in enumerate(order) for b in order[i + 1:]) % 2 == 0


def row_type(row, normal):
    counts = Counter(row)
    profile = tuple(sorted(counts.items()))
    background = min(counts, key=lambda color: (-counts[color], color))
    exceptions = sorted((color, i) for i, color in enumerate(row) if color != background)
    if len(exceptions) < 2:
        return profile, ()
    (first, u), (second, v) = exceptions
    pairs = ((p[u], p[v]) for p in normal)
    if first == second:
        pairs = (tuple(sorted(pair)) for pair in pairs)
    return profile, min(pairs)


def row_data(row, normal):
    representative = min(move(row, p) for p in normal)
    image = next(normal[p] for p in normal if move(representative, p) == row)
    stabilizer = {normal[p] for p in normal if move(representative, p) == representative}
    return row_type(row, normal), image, stabilizer


def by_types_and_labels(source, target, normal):
    """Test a common action using the two-level label quotient."""
    left = [row_data(row, normal) for row in source]
    right = [row_data(row, normal) for row in target]
    source_types = [kind for kind, _, _ in left]
    target_types = [kind for kind, _, _ in right]
    counts = Counter(source_types)
    if counts != Counter(target_types):
        return "type", None

    kernel = {0}
    for _, _, images in left:
        kernel = {a ^ b for a in kernel for b in images}
    base = {label for p, label in normal.items() if p[0] == 0}
    modulo_fiber = {a ^ b for a in base for b in kernel}
    torsor = set(normal.values())
    assert len(torsor) % len(modulo_fiber) == len(modulo_fiber) % len(kernel) == 0
    sizes = len(torsor) // len(modulo_fiber), len(modulo_fiber) // len(kernel)
    assert max(sizes) <= len(source[0])
    difference = xor_sum(label for _, label, _ in left + right)
    if difference not in modulo_fiber:
        return "coarse label", sizes
    if difference not in kernel:
        return "fiber label", sizes
    if max(counts.values()) == 1:
        destinations = {kind: i for i, kind in enumerate(target_types)}
        if not even(tuple(destinations[kind] for kind in source_types)):
            return "parity", sizes
    return "match", sizes


def by_even_row_matchings(source, target, normal):
    """Independently enumerate row permutations and all local correction labels."""
    corrections = []
    for row in source:
        images = [(move(row, p), label) for p, label in normal.items()]
        corrections.append([{label for image, label in images if image == y} for y in target])
    for order in permutations(range(len(source))):
        if even(order) and any(
            xor_sum(labels) == 0
            for labels in product(*(corrections[i][j] for i, j in enumerate(order)))
        ):
            return True
    return False


def check_row_instances():
    square = {
        tuple((sign * i + shift) % 4 for i in range(4)): (2 if sign < 0 else 0) | (shift % 2)
        for shift in range(4) for sign in (-1, 1)
    }
    source = ((1, 2, 0, 0), (1, 3, 0, 0), (2, 3, 0, 0))
    rotation = (1, 2, 3, 0)
    reflection = (0, 3, 2, 1)
    tied = ((0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 0, 1))
    square_cases = [
        (source, source, "match"),
        (source, (move(source[0], rotation), *source[1:]), "coarse label"),
        (source, (move(source[0], reflection), *source[1:]), "fiber label"),
        (source, (source[1], source[0], source[2]), "parity"),
        (source, (*source[:2], (0, 0, 0, 0)), "type"),
        (tied, (tied[1], tied[0], tied[2]), "match"),
    ]
    counts = Counter()
    for left, right, expected in square_cases:
        result, sizes = by_types_and_labels(left, right, square)
        assert result == expected
        assert (result == "match") == by_even_row_matchings(left, right, square)
        if left is source and sizes is not None:
            assert sizes == (2, 2)
        counts[result] += 1

    # The common quotient is GL(3, 2) of order 168. The label is the sum
    # of the three local translations on the 8-point row.
    translations = {tuple(x ^ a for x in range(8)): a for a in range(8)}
    linear = []
    for basis in product(range(1, 8), repeat=3):
        action = tuple(xor_sum(basis[i] for i in range(3) if x & 1 << i) for x in range(8))
        if len(set(action)) == 8:
            linear.append(action)
    assert len(linear) == 168
    rng = Random(213)
    for case in range(36):
        left = []
        for _ in range(3):
            row = [0] * 8
            for i in rng.sample(range(8), rng.randrange(3)):
                row[i] = rng.randrange(1, 3)
            left.append(tuple(row))
        common = rng.choice(linear)
        a, b = rng.choices(range(8), k=2)
        right = [move(move(row, common), tuple(x ^ shift for x in range(8)))
                 for row, shift in zip(left, (a, b, a ^ b), strict=True)]
        if case % 3 == 1:
            right.reverse()
        elif case % 3 == 2:
            row = list(right[0])
            changed = next((i for i, color in enumerate(row) if color), 0)
            row[changed] = 3
            right[0] = tuple(row)

        for action in linear:
            moved = [move(row, action) for row in left]
            result, _ = by_types_and_labels(moved, right, translations)
            assert (result == "match") == by_even_row_matchings(moved, right, translations)
            counts[result] += 1
    return counts


def check_product_charge():
    checked = 0
    for degree, arity in product(range(2, 65), repeat=2):
        child = log2(degree)
        parent = arity * child
        drop = parent * log2(parent) - arity * child * log2(child)
        assert isclose(drop, parent * log2(arity))
        log_index = arity + log2(factorial(arity))
        assert log_index - 3 * drop <= -2 + 1e-10
        checked += 1
    return checked


def interpolated_log_star(value):
    level = 0
    lower, upper = 1, 2
    while value > upper:
        level += 1
        lower, upper = upper, 2 ** upper
    return level + (1 - lower / value) / (1 - lower / upper)


def check_cutoff_charge():
    checked = 0
    child_logs = (1, 1.9, 2, 3, 4, 6, 9, 15.9, 16, 24, 128, 1000)
    arities = (*range(2, 65), 256, 65536)
    for child, arity in product(child_logs, arities):
        if log2(arity) > 2 * child:
            continue
        parent = arity * child
        drop = (arity - 1) + parent * (
            interpolated_log_star(parent) - interpolated_log_star(child)
        )
        assert arity * log2(2 * arity) <= 8 * drop
        checked += 1
    return checked


if __name__ == "__main__":
    decisions = check_row_instances()
    print(f"{decisions.total()} row decisions, including {dict(sorted(decisions.items()))}")
    print(f"{check_product_charge()} product-refinement charge checks")
    print(f"{check_cutoff_charge()} cutoff-aware charge checks")
