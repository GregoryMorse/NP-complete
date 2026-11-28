"""Exact finite frontiers for one-hidden-variable table encodings."""

from dataclasses import dataclass
from functools import cache
from itertools import product
from math import comb

from np.optimality.memory import limit_memory


@dataclass(frozen=True)
class Box:
    support: tuple
    rows: tuple

    @property
    def tuple_count(self):
        return sum(map(len, self.support))


def candidates(domains, relation):
    """Enumerate every nonempty product contained in the accepted relation."""
    rank = {row: i for i, row in enumerate(relation)}
    choices = [tuple(tuple(v for i, v in enumerate(d) if mask & (1 << i))
                     for mask in range(1, 1 << len(d))) for d in domains]
    for support in product(*choices):
        words = tuple(product(*support))
        if all(w in rank for w in words):
            yield Box(support, tuple(rank[w] for w in words))


def frontier(domains, relation, *, factor=None):
    """Return all nondominated (labels, tuples) and an attaining layout each.

    The decision recurrence clears covered rows. A positive uniform factor
    instead uses residual cardinalities and rejects any oversubscribed row.
    """
    if factor is not None and factor < 1:
        raise ValueError("uniform factor must be positive")
    source = tuple(sorted(set(relation)))
    boxes = tuple(candidates(domains, source))
    incidence = tuple(tuple(i for i, box in enumerate(boxes) if j in box.rows)
                      for j in range(len(source)))

    @cache
    def solve(remaining):
        first = next((i for i, count in enumerate(remaining) if count), None)
        if first is None:
            return ((0, 0, ()),)
        options = {}
        for i in incidence[first]:
            box = boxes[i]
            if factor is not None and not all(remaining[j] for j in box.rows):
                continue
            updated = list(remaining)
            for j in box.rows:
                updated[j] = updated[j] - 1 if factor is not None else 0
            for n, t, codes in solve(tuple(updated)):
                options.setdefault((n+1, t+box.tuple_count), (i, *codes))
        result = []
        least_tuples = float("inf")
        for (labels, tuples), codes in sorted(options.items()):
            if tuples < least_tuples:
                result.append((labels, tuples, codes))
                least_tuples = tuples
        return tuple(result)

    start = (1 if factor is None else factor,) * len(source)
    found = {(n, t): tuple(boxes[i].support for i in codes) for n, t, codes in solve(start)}
    solve.cache_clear()
    return found


def check_layout(domains, relation, size, layout, factor):
    n, t = size
    assert n == len(layout) and t == sum(len(values) for support in layout for values in support)
    for row in product(*domains):
        multiplicity = sum(all(a in values for a, values in zip(row, support)) for support in layout)
        assert (multiplicity > 0) == (row in relation)
        if factor is not None:
            assert multiplicity == (factor if row in relation else 0)


def audit():
    limit_memory(180)
    comparisons = 0
    for ports in range(5):
        domains = ((0, 1),) * ports
        allowed = tuple(w for w in product(*domains) if any(w))
        for q in (None, 1, 2) if ports <= 3 else (None, 1):
            r = frontier(domains, allowed, factor=q)
            factor = 1 if q is None else q
            assert set(r) == {(factor*ports, factor*(ports**2+comb(ports, 2)))}
            for size, layout in r.items():
                check_layout(domains, allowed, size, layout, q)
                comparisons += 1
    domains = ((0, 1),) * 3
    universe = tuple(product(*domains))
    crossing, decision_strictly_better = [], []
    for bits in range(1 << len(universe)):
        allowed = tuple(w for i, w in enumerate(universe) if bits & (1 << i))
        decision, exact = (frontier(domains, allowed, factor=q) for q in (None, 1))
        if len(decision)>1 or len(exact)>1:
            crossing.append((bits, list(decision), list(exact)))
        if set(decision) != set(exact):
            decision_strictly_better.append((bits, list(decision), list(exact)))
        for q, result in ((None, decision), (1, exact)):
            for size, layout in result.items():
                check_layout(domains, allowed, size, layout, q)
                comparisons += 1
    print(dict(layouts_checked=comparisons, crossing=crossing[:4],
               crossing_relations=len(crossing), decision_gains=len(decision_strictly_better),
               first_decision_gain=decision_strictly_better[:1]))


if __name__ == "__main__":
    audit()
