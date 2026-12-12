"""Independent finite check of the critical-assignment hypothesis in RR096.

Run with python -Bm np.research.maxsat.verify_truth_minima. Group simple
clause sets by their inclusion minima. Within a group every other row is
an optional strict superset, so the group has exactly 2^optional members.
Only the smallest and largest members are run through the Python compiler.
"""

from itertools import product

from np.model import CNF
from np.optimality.memory import limit_memory
from .clause_frontier import minimal_rows


def antichains(rows):
    """Visit each incomparable family once, in nondecreasing row length."""
    supersets = {r: {q for q in rows if set(r) < set(q)} for r in rows}

    def visit(start, chosen, optional):
        yield chosen, optional
        for i in range(start, len(rows)):
            r = rows[i]
            if r not in optional:
                yield from visit(i + 1, (*chosen, r), optional | supersets[r])

    yield from visit(0, (), set())


def minima(masks, full):
    """Dynamic programming over truth tables, separately minimizing each cost."""
    best = {full: (0, 0, 0)}
    for r, mask in masks.items():
        for truth, (count, mass, width) in tuple(best.items()):
            candidate = (count + 1, mass + len(r), max(width, len(r)))
            key = truth & mask
            best[key] = tuple(map(min, best.get(key, candidate), candidate))
    assert len(best) == full + 1
    return best


def census(n):
    if not 0 <= n <= 3:
        raise ValueError('exhaustive census supports zero through three variables')
    rows = sorted((tuple(i * sign for i, sign in enumerate(signs, 1) if sign)
                   for signs in product((-1, 0, 1), repeat=n)), key=len)
    words = tuple(product((False, True), repeat=n))
    masks = {r: sum(1 << i for i, w in enumerate(words) if CNF(n, (r,)).accepts(w)) for r in rows}
    full = (1 << len(words)) - 1
    best = minima(masks, full)

    def truth(tape):
        value = full
        for r in tape:
            value &= masks[r]
        return value

    def critical(r, tape, value):
        private = truth(q for q in tape if q != r) & ~value
        # The first bit in itertools.product is the most significant.
        return any(private & (1 << i) and
                   all(value & (1 << (i ^ (1 << (n - abs(lit))))) for lit in r)
                   for i in range(len(words)))

    groups = total = certified = mixed = outside = 0
    for tape, optional in antichains(rows):
        largest = (*tape, *optional)
        expected = tuple(sorted(tape))
        assert minimal_rows(CNF(n, tape)) == minimal_rows(CNF(n, largest)) == expected
        value = truth(tape)
        assert value == truth(largest)
        signs = {x for r in tape for x in r}
        unate = all(-x not in signs for x in signs)
        ok = all(critical(r, tape, value) for r in tape)
        size = len(tape), sum(map(len, tape)), max(map(len, tape), default=0)
        assert not unate or ok
        assert not ok or size == best[value]
        weight = 1 << len(optional)
        groups += 1
        total += weight
        certified += weight * ok
        mixed += weight * (ok and not unate)
        outside += weight * (size != best[value])
    assert total == 2 ** (3 ** n)
    return dict(variables=n, antichains=groups, clause_sets=total, critical=certified,
                mixed_sign_critical=mixed, misses_a_minimum=outside,
                optimal_without_critical=total - certified - outside)


if __name__ == '__main__':
    limit_memory(128)
    for variables in range(4):
        print(census(variables))
