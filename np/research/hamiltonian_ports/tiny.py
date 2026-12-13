"""Exhaustive size certificate for the atlas example with exactly three tours.

The order is lexicographic (vertices, arcs). The objects are loopless simple
directed graphs. Cycle rotations agree, reversals are distinct. A singleton
has a path and no cycle. The empty path is counted once.
"""

from functools import lru_cache
from itertools import permutations


def _tour_masks(n, cycle, arcs):
    if cycle and n < 2:
        return
    for order in permutations(range(n)):
        if cycle:
            if order[0] != 0:
                continue
            order += (0,)
        yield sum(arcs[a, b] for a, b in zip(order, order[1:]))


def _space(n, cycle):
    arcs = {e: 1 << i for i, e in enumerate(permutations(range(n), 2))}
    tours = tuple(_tour_masks(n, cycle, arcs))
    return arcs, tours


def _count(mask, tours):
    return sum(mask & t == t for t in tours)


@lru_cache(maxsize=2)
def minimum_three(cycle):
    """Stop only after checking every graph at the first feasible vertex count."""
    checked = 0
    for n in range(5 if cycle else 4):
        arcs, tours = _space(n, cycle)
        checked += 1 << len(arcs)
        best = min((m.bit_count() for m in range(1 << len(arcs)) if _count(m, tours) == 3),
                   default=None)
        if best is not None:
            return n, best, checked
    raise AssertionError('No graph with three tours in the search range')


def check_three(graph, cycle):
    n, m, checked = minimum_three(cycle)
    if not graph.directed or (graph.nvertices, len(graph.edges)) != (n, m):
        raise AssertionError('Example misses the lexicographic minimum')
    arcs, tours = _space(n, cycle)
    if _count(sum(arcs[e] for e in graph.edges), tours) != 3:
        raise AssertionError('Displayed graph does not have exactly three tours')
    return dict(example='binary', vertices=n, arcs=m, checked=checked)
