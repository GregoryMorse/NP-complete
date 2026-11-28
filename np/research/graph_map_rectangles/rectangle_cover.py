"""Exact local clause frontiers with two retained one-hot blocks through order four."""

from functools import lru_cache


def false_literals(order, coords, offset):
    """Shortest literals on one block whose falsifying labels are coords."""
    positive = tuple(offset + i + 1 for i in range(order) if not coords & (1 << i))
    if coords.bit_count() == 1 and len(positive) > 1:
        return (-(offset + coords.bit_length()),)
    return positive


def rectangles(order, forbidden):
    """Each mask covers forbidden label pairs and carries one actual clause."""
    subsets = range(1, 1 << order)
    for left in subsets:
        for right in subsets:
            mask = sum(right << (u * order) for u in range(order) if left & (1 << u))
            if mask & ~forbidden:
                continue
            yield mask, false_literals(order, left, 0) + false_literals(order, right, order)


def pareto(width_three, order, forbidden):
    """Enumerate every (clause count, occurrences, width) frontier vector."""
    choices = tuple((area, row) for area, row in rectangles(order, forbidden)
                    if not width_three or len(row) <= 3)

    @lru_cache(maxsize=None)
    def cover(remaining):
        if remaining == 0:
            return {(0, 0, 0): ()}
        first = remaining & -remaining
        metrics = {}
        for area, row in choices:
            if not first & area:
                continue
            for (clauses, occurrences, width), rows in cover(remaining & ~area).items():
                cost = (clauses + 1, occurrences + len(row), max(width, len(row)))
                metrics.setdefault(cost, (row, *rows))
        return {cost: rows for cost, rows in metrics.items() if not any(
            alt != cost and all(a <= b for a, b in zip(alt, cost)) for alt in metrics)}

    return cover(forbidden)


def rejected(order, rows):
    """Evaluate ordinary signed CNF on every retained one-hot pair."""
    mask = 0
    for left in range(order):
        for right in range(order):
            true = {left + 1, order + right + 1}
            if any(not any((abs(lit) in true) == (lit > 0) for lit in row) for row in rows):
                mask |= 1 << (left * order + right)
    return mask


def check_small():
    """Brute-force all raw nonrepeating signed clauses and subsets at order two."""
    from itertools import product

    raw = [tuple(sign * i for i, sign in enumerate(signs, 1) if sign)
           for signs in product((-1, 0, 1), repeat=4)]
    for width_three in (False, True):
        for forbidden in range(16):
            candidates = {}
            for row in raw:
                mask = rejected(2, [row])
                if mask and not mask & ~forbidden and (not width_three or len(row) <= 3):
                    candidates[mask] = min(len(row), candidates.get(mask, len(row)))
            masks = list(candidates)
            costs = set()
            for keep in product((False, True), repeat=len(masks)):
                covered, widths = 0, []
                for mask, take in zip(masks, keep, strict=True):
                    if take:
                        covered |= mask
                        widths.append(candidates[mask])
                if covered == forbidden:
                    costs.add((len(widths), sum(widths), max(widths, default=0)))
            expected = {cost for cost in costs if not any(
                alt != cost and all(a <= b for a, b in zip(alt, cost)) for alt in costs)}
            assert set(pareto(width_three, 2, forbidden)) == expected
    return len(raw)
