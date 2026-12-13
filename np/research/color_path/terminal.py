"""Independent ternary-clause lower bound. See TERMINAL.md for the cutoff.

Run with python -X utf8 -Bum np.research.color_path.terminal.
Roles 0..2 are fixed colors, 3..5 are Boolean ports, 6 onwards are private.
"""

from collections import Counter
from itertools import combinations, permutations, product

from np.optimality.memory import limit_memory, peak_memory


ROWS = tuple(product(range(2), repeat=3))
PINS = (0, 1, 2)
PORTS = {3, 4, 5}
BAD = ((0, 0, 0), (0, 0, 1))


def construction(mode):
    """Return forbidden word, private order and edges for each upper bound."""
    path = ((6, 7), (6, 8), (7, 9))
    if mode == 'decision':
        return BAD[0], 4, path + ((0, 6), (3, 7), (4, 8), (1, 8), (5, 9), (1, 9))
    if mode not in ('exact', 'strict_division'):
        raise ValueError('unknown counting mode')
    # Read port 4, then 3. Compare to the complemented first literal at port 5.
    return BAD[1], 4 + int(mode == 'strict_division'), path + (
        (0, 6), (3, 7), (4, 8), (1, 8), (0, 9), (5, 9), (4, 6), (3, 9))


def inventory(n, edges):
    """Count by direct word enumeration, independently of the search masks."""
    return tuple(sum(all(word[i] != word[j] for i, j in edges)
                     for tail in product(range(3), repeat=n)
                     for word in (PINS + row + tail,)) for row in ROWS)


def shapes(n, budget):
    """One representative of each connected internal graph up to relabeling."""
    seen = set()
    for size in range(n-1, budget-4+1):
        for edges in combinations(combinations(range(n), 2), size):
            if edges in seen:
                continue
            for p in permutations(range(n)):
                seen.add(tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in edges)))
            reached = {0}
            for _ in range(n-1):
                for i, j in edges:
                    if i in reached or j in reached:
                        reached.update((i, j))
            if len(reached) != n:
                continue
            degree = [sum(i in e for e in edges) for i in range(n)]
            # Every critical private vertex needs degree at least three.
            needed = tuple(max(0, 3-d) for d in degree)
            if size + sum(needed) <= budget:
                yield edges, needed


def contacts(bad, needed, remaining):
    """Allow at most one external neighbor per forbidden color at each vertex."""
    groups = [(None,) + tuple(i for i, x in enumerate(PINS + bad) if x == c) for c in PINS]
    options = [tuple(i for i in choices if i is not None) for choices in product(*groups)]
    options = [t for t in options if len(t) <= 2]

    def assign(prefix, left):
        i = len(prefix)
        if i == len(needed):
            external = set().union(*prefix)
            if PORTS <= external and external & {0, 1}:
                yield tuple((u, j+6) for j, roles in enumerate(prefix) for u in roles)
            return
        maximum = left - sum(needed[i+1:])
        for t in options:
            if needed[i] <= len(t) <= maximum:
                yield from assign(prefix + (t,), left-len(t))

    yield from assign((), remaining)


def census(n, bad):
    # For 1..4 helpers exhaust every critical size. With 5 only costs <=10
    # could improve the edge optimum. Larger critical graphs need >=11 edges.
    budget = n*(n-1)//2 + 2*n if n <= 4 else 10
    pairs = tuple((u, v) for v in range(6, 6+n) for u in range(v))
    tails = tuple(product(range(3), repeat=n))
    full = (1 << len(tails))-1
    masks = {(e, r): sum(1 << i for i, t in enumerate(tails)
                         if (PINS+r+t)[e[0]] != (PINS+r+t)[e[1]])
             for e in pairs for r in ROWS}
    positive = tuple(r for r in ROWS if r != bad)

    def accepted(edges, row):
        bits = full
        for e in edges:
            bits &= masks[e, row]
        return bits

    stats = Counter()
    for internal, needed in shapes(n, budget):
        graph = tuple((i+6, j+6) for i, j in internal)
        for external in contacts(bad, needed, budget-len(graph)):
            edges = graph + external
            stats['examined'] += 1
            if accepted(edges, bad):
                continue
            words = [accepted(edges, r) for r in positive]
            if not all(words):
                continue
            stats['decision'] += 1
            counts = {w.bit_count() for w in words}
            if n < 4 or len(edges) < 9 or (n == 4 and min(counts) != 1):
                raise AssertionError(('small decision or strict graph', bad, n, edges))
            if len(counts) == 1:
                raise AssertionError(('uniform core', bad, n, edges))
            if len(edges) == 9:
                # Any extra edge reaching a fresh vertex contributes the same
                # multiplier on all rows. Try every other possible extra edge.
                for e in pairs:
                    if e in edges:
                        continue
                    stats['augmentations'] += 1
                    sizes = {(w & masks[e, r]).bit_count() for w, r in zip(words, positive)}
                    if 0 not in sizes and len(sizes) == 1:
                        raise AssertionError(('uniform augmentation', bad, n, edges, e))
    return stats


def main():
    limit_memory(256)
    for mode, order, cost, expected in (
        ('decision', 4, 9, (0, 1, 1, 4, 1, 2, 3, 5)),
        ('exact', 4, 11, (1, 0, 1, 1, 1, 1, 1, 1)),
        ('strict_division', 5, 11, (3, 0, 3, 3, 3, 3, 3, 3)),
    ):
        bad, n, edges = construction(mode)
        counts = inventory(n, edges)
        if ((n, len(edges), len(set(edges))) != (order, cost, cost)
                or counts != expected or counts[ROWS.index(bad)]):
            raise AssertionError((mode, n, edges, counts))
        print(mode, n, cost, counts)
    for n, expected in enumerate(((0, 0), (0, 0), (0, 0), (36, 88), (246, 36)), 1):
        for bad, total in zip(BAD, expected):
            stats = census(n, bad)
            if stats['decision'] != total:
                raise AssertionError((n, bad, stats))
            print(n, bad, dict(stats))
    print('Peak bytes', peak_memory())


if __name__ == '__main__':
    main()
