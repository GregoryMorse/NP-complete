"""Compact binary ILP for an indexed exact cover with a sparse universe bound."""

from np.classic import BinaryILP
from np.encodings.cover_incidence import indexed_columns


def compile_cover(cover):
    columns = indexed_columns(cover.sets)
    if len(columns) != cover.universe:
        return BinaryILP(0, ((),), (-1,), 1, 1)
    n = len(cover.sets)
    rows, rhs = [], []
    bits = 1
    # The successful preflight bounds the universe by the stored incidences.
    for e in range(cover.universe):
        column = [0] * n
        for i in columns[e]:
            column[i] = 1
        if len(columns[e]) > 1:
            rows.append(tuple(column))
            rhs.append(1)
            bits = 2
        rows.append(tuple(-v for v in column))
        rhs.append(-1)
    return BinaryILP(n, tuple(rows), tuple(rhs), bits, bits)
