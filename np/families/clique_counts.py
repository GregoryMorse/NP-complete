"""Native exact-cardinality clique sets and counts on adjacency bitsets."""

from functools import lru_cache
from math import comb


def count(adjacency, size):
    @lru_cache(None)
    def visit(mask, need):
        if need == 0:
            return 1
        vertices = mask.bit_count()
        if vertices < need:
            return 0
        if need == 1:
            return vertices
        if all(
            (adjacency[v] & mask).bit_count() == vertices - 1
            for v in range(len(adjacency))
            if mask & (1 << v)
        ):
            return comb(vertices, need)
        bit = mask & -mask
        v = bit.bit_length() - 1
        return visit(mask ^ bit, need) + visit((mask ^ bit) & adjacency[v], need - 1)

    return visit((1 << len(adjacency)) - 1, size)


def sets(adjacency, size):
    def visit(mask, need, selected):
        if need == 0:
            yield selected
            return
        if mask.bit_count() < need:
            return
        bit = mask & -mask
        v = bit.bit_length() - 1
        yield from visit(mask ^ bit, need, selected)
        yield from visit((mask ^ bit) & adjacency[v], need - 1, selected + (v,))

    yield from visit((1 << len(adjacency)) - 1, size, ())
