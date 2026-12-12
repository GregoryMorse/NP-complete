"""Independent census of paired obligations on three binary variables."""

from collections import Counter
from functools import lru_cache

from np.model import CNF
from .routes import build, HITTING

# Bits in a selection are ordered as negative x,y,z then positive x,y,z.
# A second layer of bits represents families of selections.
ALL = range(64)
WORDS = tuple(w for w in ALL if w.bit_count() <= 3)
BUDGET = sum(1 << w for w in WORDS)
HIT = tuple(sum(1 << w for w in WORDS if w & m) for m in ALL)
GUARDS = (9, 18, 36)
CLAUSES = tuple(m for m in ALL if all(m & g != g for g in GUARDS))


def antichains(rows, chosen=()):
    """Increasing order, with exactly the incomparable later supports retained."""
    yield chosen
    for i, x in enumerate(rows):
        yield from antichains(tuple(y for y in rows[i+1:] if y & x not in (x, y)), (*chosen, x))


def status(ob):
    f = BUDGET
    for m in ob:
        f &= HIT[m]
    return f


def minimal_cost(f):
    """Solve independent minima for row count, total incidence and largest support.

    Strengthen every eligible row to an inclusion-minimal one. This can only
    reject more negative words and never raises any of the costs. Hitting
    every maximal negative suffices by monotonicity on the budget downset.
    """
    failures = [w for w in WORDS if not (1 << w) & f]
    allowed = [m for m in ALL if f & HIT[m] == f]
    minimal = [m for m in allowed if not any(j != m and j & m == j for j in allowed)]
    maximal = [w for w in failures if not any(w != v and w & v == w for v in failures)]
    options = {w: [m for m in minimal if not w & m] for w in maximal}

    @lru_cache(None)
    def visit(remaining):
        if not remaining:
            return 0, 0, 0
        first = min((options[w] for w in maximal if remaining >> w & 1), key=len)
        costs = []
        for m in first:
            r, i, k = visit(remaining & HIT[m])
            costs.append((r+1, i+m.bit_count(), max(k, m.bit_count())))
        return tuple(map(min, zip(*costs)))

    return visit(sum(1 << w for w in maximal))


def repairs(ob, good):
    def works(w, m):
        return all(any(not v & ~(w | (1 << i)) for v in good) for i in range(6) if m >> i & 1)
    return all(any(not w & m and all(w & q for q in ob if q != m) and works(w, m)
                   for w in WORDS) for m in ob)


def pack(good, size):
    """Every pair of failures must contain a successful word in its union."""
    def search(pool, k):
        if not k:
            return ()
        if len(pool) < k:
            return None
        for i, w in enumerate(pool):
            nxt = [u for u in pool[i+1:] if any(v & (w | u) == v for v in good)]
            found = search(nxt, k-1)
            if found is not None:
                return (w, *found)
        return None

    # Extend rejected words to maximal rejections, retaining pairwise separation.
    failures = [w for w in WORDS if w not in good]
    return search([w for w in failures if not any(w != u and w & u == w for u in failures)], size)


def census():
    best, stats = {}, Counter()
    for tape in antichains(CLAUSES):
        ob = tape + tuple(g for g in GUARDS if not any(m & g == m for m in tape))
        f = status(ob)
        if f not in best:
            best[f] = minimal_cost(f)
        cost = len(ob), sum(m.bit_count() for m in ob), max(m.bit_count() for m in ob)
        good = [w for w in WORDS if f >> w & 1]
        assert all(all(w & g for g in GUARDS) for w in good)
        optimal = cost == best[f]
        certified = repairs(ob, good)
        assert not certified or optimal
        stats['antichains'] += 1
        stats['optimal'] += optimal
        stats['repair'] += certified
        if optimal and not certified:
            stats['optima_without_repair'] += 1
            if pack(good, len(ob)) is not None:
                stats['row_packing_without_repair'] += 1
            else:
                # Two complementary words give flexibility and distance
                # three. All three source clauses meet the binary budget.
                assert len(good) == 2 and good[0] ^ good[1] == 63
                assert len(tape) == 3 and all(m.bit_count() == 2 for m in tape)
                stats['isolated_without_either'] += 1
    stats['truth_tables'] = len(best)
    example = CNF(3, ((-1, -3), (-1, -2), (1, 2)))
    output = build(example, HITTING).target
    masks = tuple(sum(1 << i for i in row) for row in output.sets)
    assert masks == (5, 3, 24, 9, 18, 36)
    good = [w for w in WORDS if status(masks) >> w & 1]
    assert good == [14, 21, 49] and not repairs(masks, good)
    assert best[status(masks)] == (6, 12, 2)
    assert pack(good, 6) == (7, 13, 19, 22, 28, 42)
    return dict(stats)
