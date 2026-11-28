"""Minimum separated start regions for two-anchor graph attachments."""

from itertools import islice
from math import isqrt


def _triangular(order):
    return order * (order + 1) // 2


def _ceiling_triangle(value):
    order = (isqrt(8 * value + 1) - 1) // 2
    return order + int(_triangular(order) < value)


def anchor_regions(variables, tables):
    """Return the minimum anchor order and the first table start."""
    table_region = _ceiling_triangle(tables)
    starts = _ceiling_triangle(variables + _triangular(table_region))
    return starts + 3, starts - table_region


def ordered_attachments(variables, tables):
    """Allocate distinct pairs in variable order followed by table order."""
    order, cut = anchor_regions(variables, tables)

    def pairs(starts, count):
        return tuple(islice(((a, b) for a in starts for b in range(a + 3, order)), count))

    return order, pairs(range(cut), variables) + pairs(range(cut, order - 3), tables)
