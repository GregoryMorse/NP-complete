"""Direct triangular one-hot partitions or functional binary verification."""

from itertools import combinations
from .exact_one import emit as exactly_one

ENCODINGS = ("direct", "compact", "binary")


def plan(p, backend, *, width_three=False, domain_encoding="direct"):
    if domain_encoding not in ENCODINGS:
        raise ValueError("unknown partition encoding")
    n = p.graph.nvertices
    k = min(n, max(0, p.threshold))

    def constant(truth, known=()):
        c = backend(0, constant=False, width_three=width_three)
        if not truth:
            c.clause(())
        return c, lambda w: (), lambda w: known

    if p.threshold < 0:
        return constant(False)
    if not n:
        return constant(True)
    if not k:
        return constant(False)
    if k == 1:
        return constant(p.accepts((0,) * n), (0,) * n)
    if not p.graph.edges:
        return constant(k == n, tuple(range(n)))
    if domain_encoding == "binary":
        if k == 2 and len(p.graph.edges) == n * (n - 1) // 2:
            c = backend(n - 1, constant=False, width_three=width_three)
            return c, lambda w: tuple(map(bool, w[1:])), lambda w: (0, *map(int, w))
        return binary_plan(p, backend, k, width_three)
    dimensions = tuple(min(i + 1, k) for i in range(n))
    rows = []
    cursor = 1
    for d in dimensions:
        rows.append(tuple(range(cursor, cursor + d)))
        cursor += d
    c = backend(cursor - 1, constant=False, width_three=width_three)
    for row in rows:
        exactly_one(c, row, compact=domain_encoding == "compact")
    # Introducing block a requires block a-1 at an earlier vertex. Induction
    # enforces precisely restricted-growth labels, without a color factorial.
    for i, row in enumerate(rows):
        for a, literal in enumerate(row[1:], 1):
            c.clause(
                (-literal,) + tuple(old[a - 1] for old in rows[:i] if len(old) >= a)
            )
    edges = set(p.graph.edges)
    for i, j in combinations(range(n), 2):
        if (i, j) not in edges:
            for a, b in zip(rows[i], rows[j]):
                c.clause((-a, -b))

    def encode(w):
        return tuple(value == a for value, d in zip(w, dimensions) for a in range(d))

    def decode(w):
        return tuple(next(a for a, v in enumerate(row) if w[v - 1]) for row in rows)

    return c, encode, decode


def binary_plan(p, backend, k, width_three):
    from .logic import Logic
    from .binary_domains import upper_bound_clauses
    from .value_precedence import less_equal, increment, maximum

    n = p.graph.nvertices
    ds = tuple(min(i + 1, k) for i in range(n))
    widths = tuple((d - 1).bit_length() for d in ds)
    width = (k - 1).bit_length()
    c = backend(sum(widths), width_three=width_three)
    logic = Logic(c)
    raw = []
    words = []
    cursor = 1
    for d, b in zip(ds, widths):
        row = tuple(range(cursor, cursor + b))
        cursor += b
        raw.append(row)
        words.append(row + (logic.false,) * (width - b))
        if d < (1 << b):
            for clause in upper_bound_clauses(row, d - 1):
                logic.clause(clause)
    prefix = (logic.false,) * width
    for i in range(1, n):
        logic.clause(
            (less_equal(logic, words[i] + (logic.false,), increment(logic, prefix)),)
        )
        if i < n - 1:
            prefix = maximum(logic, prefix, words[i])
    edges = set(p.graph.edges)
    for i, j in combinations(range(n), 2):
        if (i, j) not in edges:
            logic.clause(tuple(logic.xor(a, b) for a, b in zip(words[i], words[j])))
    return (
        c,
        lambda w: tuple(
            bool(v & (1 << i)) for v, b in zip(w, widths) for i in range(b)
        ),
        lambda w: tuple(
            sum(1 << i for i, v in enumerate(row) if w[v - 1]) for row in raw
        ),
    )
