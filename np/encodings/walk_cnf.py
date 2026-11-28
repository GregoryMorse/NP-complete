"""Unique sentinel padding and canonical order for variable-length walks."""

from itertools import combinations
from .exact_one import emit as exactly_one
from .binary_domains import upper_bound_clauses
from np.families.partitions import adjacency
from np.families.independent_sets import components, indices

ENCODINGS = ("direct", "compact")


def plan(p, backend, *, width_three=False, domain_encoding="direct"):
    if domain_encoding not in ENCODINGS:
        raise ValueError("unknown walk encoding")
    n = p.graph.nvertices
    lower = p.minimum
    if lower > n:
        c = backend(0, constant=False, width_three=width_three)
        c.clause(())
        return c, lambda w: (), lambda w: ()
    if n == 1:
        return (
            backend(0, constant=False, width_three=width_three),
            lambda w: (),
            lambda w: (0,),
        )
    adj = adjacency(p.graph)
    groups = components(adj, (1 << n) - 1)
    impossible = max((group.bit_count() for group in groups), default=0) < lower
    if p.cyclic:
        impossible = impossible or all(
            sum((adj[v] & group).bit_count() for v in indices(group))
            == 2 * (group.bit_count() - 1)
            for group in groups
        )
    if impossible:
        c = backend(0, constant=False, width_three=width_three)
        c.clause(())
        return c, lambda w: (), lambda w: ()
    if not p.graph.edges:
        # The only paths are the n singleton vertices. An index needs the
        # information-theoretic minimum ceil(log2(n)) Boolean input bits.
        width = (n - 1).bit_length()
        c = backend(width, constant=False, width_three=width_three)
        for row in upper_bound_clauses(tuple(range(1, width + 1)), n - 1):
            c.clause(row)
        return (
            c,
            lambda w: tuple(bool(w[0] & (1 << i)) for i in range(width)),
            lambda w: (sum(1 << i for i in range(width) if w[i]),),
        )
    rows = []
    cursor = 1
    for i in range(n):
        d = n + int(i >= lower)
        rows.append(tuple(range(cursor, cursor + d)))
        cursor += d
    c = backend(cursor - 1, constant=False, width_three=width_three)
    for row in rows:
        exactly_one(c, row, compact=domain_encoding == "compact")
    for i in range(lower, n - 1):
        c.clause((-rows[i][n], rows[i + 1][n]))
    for a, b in combinations(range(n), 2):
        for v in range(n):
            c.clause((-rows[a][v], -rows[b][v]))
    edges = set(p.graph.edges)
    forbidden = tuple(
        (a, b)
        for a in range(n)
        for b in range(n)
        if a != b and tuple(sorted((a, b))) not in edges
    )
    for i in range(n - 1):
        for a, b in forbidden:
            c.clause((-rows[i][a], -rows[i + 1][b]))
    # Path endpoints choose one reversal; cycles additionally root at minimum.
    first = 1 if p.cyclic else 0
    if p.cyclic:
        for i in range(1, n):
            for b, a in combinations(range(n), 2):
                c.clause((-rows[0][a], -rows[i][b]))
    for i in range(max(2 if p.cyclic else 1, lower - 1), n):
        end = (-rows[i + 1][n],) if i < n - 1 else ()
        for b, a in combinations(range(n), 2):
            c.clause((-rows[first][a], -rows[i][b]) + end)
        if p.cyclic:
            for a, b in forbidden:
                c.clause((-rows[0][a], -rows[i][b]) + end)

    def encode(w):
        padded = w + (n,) * (n - len(w))
        return tuple(
            value == a for value, row in zip(padded, rows) for a in range(len(row))
        )

    def decode(w):
        values = tuple(next(a for a, v in enumerate(row) if w[v - 1]) for row in rows)
        return values[: values.index(n)] if n in values else values

    return c, encode, decode
