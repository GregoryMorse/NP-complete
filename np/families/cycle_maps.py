"""Counted transfers for cycle patterns; raw walks and embeddings differ."""

from functools import lru_cache
from np.graphs import cycles


@lru_cache(maxsize=64)
def cycle_order(graph):
    n = graph.nvertices
    if n < (2 if graph.directed else 3):
        return None
    adjacency = graph.adjacency
    if any(len(row) != (1 if graph.directed else 2) for row in adjacency):
        return None
    if graph.directed:
        incoming = [0] * n
        for row in adjacency:
            incoming[row[0]] += 1
        if any(d != 1 for d in incoming):
            return None
    order = [0]
    seen = {0}
    previous = None
    current = 0
    for _ in range(n - 1):
        choices = tuple(
            v for v in adjacency[current] if graph.directed or v != previous
        )
        v = choices[0]
        if v in seen:
            return None
        order.append(v)
        seen.add(v)
        previous, current = current, v
    return tuple(order) if 0 in adjacency[current] else None


def _multiply(a, b):
    n = len(a)
    result = [[0] * n for _ in range(n)]
    for i, row in enumerate(a):
        for k, x in enumerate(row):
            if x:
                for j, y in enumerate(b[k]):
                    if y:
                        result[i][j] += x * y
    return result


def closed_walk_count(graph, length):
    """Trace(A**length), with sparse step-DP or matrix powering."""
    if type(length) is not int or length < 0:
        raise ValueError("nonnegative walk length required")
    h = graph.nvertices
    if not h:
        return 0
    arcs = tuple((u, v) for u, row in enumerate(graph.adjacency) for v in row)
    if length * h * max(1, len(arcs)) <= h**3 * max(1, length.bit_length()):
        total = 0
        for root in range(h):
            values = [0] * h
            values[root] = 1
            for _ in range(length):
                following = [0] * h
                for a, b in arcs:
                    following[b] += values[a]
                values = following
            total += values[root]
        return total
    matrix = [[0] * h for _ in range(h)]
    for a, b in arcs:
        matrix[a][b] = 1
    result = [[int(i == j) for j in range(h)] for i in range(h)]
    power = length
    while power:
        if power & 1:
            result = _multiply(result, matrix)
        power //= 2
        if power:
            matrix = _multiply(matrix, matrix)
    return sum(result[i][i] for i in range(h))


def count(p):
    order = cycle_order(p.pattern)
    if order is None:
        return None
    n = len(order)
    if not p.injective:
        return closed_walk_count(p.host, n)
    if p.host.nvertices != n:
        return None
    if p.induced and len(p.host.edges) != len(p.pattern.edges):
        return 0
    factor = n if p.pattern.directed else 2 * n
    return factor * sum(1 for _ in cycles(p.host))


def spanning_order(p):
    return (
        cycle_order(p.pattern)
        if p.injective and p.pattern.nvertices == p.host.nvertices
        else None
    )


def spanning_models(p, order):
    if p.induced and len(p.host.edges) != len(p.pattern.edges):
        return
    n = len(order)
    for cycle in cycles(p.host):
        orientations = (
            (cycle,) if p.host.directed else (cycle, (cycle[0],) + cycle[:0:-1])
        )
        for oriented in orientations:
            for shift in range(n):
                images = oriented[shift:] + oriented[:shift]
                witness = [None] * n
                for u, v in zip(order, images):
                    witness[u] = v
                yield tuple(witness)
