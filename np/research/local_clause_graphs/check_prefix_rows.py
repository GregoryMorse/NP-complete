"""Independent bounded check of the first-true literal graph and cube costs."""

from functools import cache
from itertools import combinations, product
from math import comb

from np.classic import VertexSubset, normalized_clauses, threecnf_to_independent_set
from np.graphs import Graph
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory


def prefix_graph(source, factor):
    """With factor=None, a clause admits one choice per satisfied literal."""
    rows = normalized_clauses(source)
    if () in rows:
        return VertexSubset(Graph(0, (), False), 1, "independent-set"), lambda _: ()

    n = source.nvars
    edges = [(2 * i, 2 * i + 1) for i in range(n)]
    blocks = []
    order = 2 * n
    for row in rows:
        d = len(row)
        repeats = factor or 1
        block = tuple(range(order, order + d * repeats))
        blocks.append(block)
        edges.extend(combinations(block, 2))
        for position, lit in enumerate(row):
            for vertex in block[position * repeats:(position + 1) * repeats]:
                required = (lit,) if factor is None else (*(-v for v in row[:position]), lit)
                edges.extend((2 * (abs(v) - 1) + int(v < 0), vertex) for v in required)
        order += len(block)

    def mark(w):
        selected = {2 * i + int(bit) for i, bit in enumerate(w)}
        for block, row in zip(blocks, rows):
            first = next(i for i, lit in enumerate(row) if w[abs(lit) - 1] == (lit > 0))
            selected.add(block[first * (factor or 1)])
        return tuple(i in selected for i in range(order))

    return VertexSubset(Graph(order, tuple(edges), False), n + len(rows), "independent-set"), mark


def min_uniform_cost(d, factor):
    worlds = tuple(w for w in product((0, 1), repeat=d) if any(w))
    cubes = tuple(
        (tuple(i for i, w in enumerate(worlds)
               if all(p is None or x == p for x, p in zip(w, cube))),
         sum(p is not None for p in cube))
        for cube in product((None, 0, 1), repeat=d) if 1 in cube
    )

    @cache
    def solve(remaining):
        if not any(remaining):
            return 0, 0
        first = next(i for i, c in enumerate(remaining) if c)
        candidates = []
        for covered, weight in cubes:
            if first in covered and all(remaining[i] for i in covered):
                covered = set(covered)
                after = tuple(c - int(i in covered) for i, c in enumerate(remaining))
                vertices, edges = solve(after)
                candidates.append((1 + vertices, weight + edges))
        return min(v for v, _ in candidates), min(e for _, e in candidates)

    return solve((factor,) * len(worlds))


def cases():
    yield CNF(0, (), 3)
    yield CNF(0, ((),), 3)
    for n in range(1, 4):
        pool = tuple(range(-n, 0)) + tuple(range(1, n + 1))
        raw = tuple(row for d in range(4) for row in product(pool, repeat=d))
        yield CNF(n, (), 3)
        yield from (CNF(n, (row,), 3) for row in raw)
        clean = sorted({row for raw_row in raw for row in normalized_clauses(CNF(n, (raw_row,), 3))})
        yield from (CNF(n, rows, 3) for rows in combinations(clean, 2))
        yield CNF(n, tuple(tuple(i if bit else -i for i, bit in enumerate(w, 1))
                           for w in product((False, True), repeat=n)), 3)
        yield CNF(n, ((n,), (n, n), (n, -n)), 3)


def enumerate_independent(target):
    order = target.graph.nvertices
    edges = tuple((1 << u) | (1 << v) for u, v in target.graph.edges)
    for k in range(target.threshold, order + 1):
        for chosen in combinations(range(order), k):
            bits = sum(1 << v for v in chosen)
            if not any(bits & edge == edge for edge in edges):
                yield tuple(bool(bits & (1 << v)) for v in range(order))


def main():
    limit_memory(90)
    for d in range(1, 4):
        for c in range(1, 4):
            assert min_uniform_cost(d, c) == (d * c, c * d * (d + 1) // 2)

    profiles = full_profiles = decisions = strict = saved = 0
    for source in cases():
        n = source.nvars
        widths = tuple(map(len, normalized_clauses(source)))
        worlds = tuple(w for w in product((False, True), repeat=n) if source.accepts(w))
        old = threecnf_to_independent_set(source)
        exact, mark = prefix_graph(source, 1)
        # The file's registered tuple path stays a reference until Lean replay is wired.
        assert exact.graph.nvertices <= old.target.graph.nvertices
        assert len(exact.graph.edges) <= len(old.target.graph.edges)
        saved += exact.graph.nvertices < old.target.graph.nvertices
        for factor in (None, 1, 2):
            target, encode = (exact, mark) if factor == 1 else prefix_graph(source, factor)
            sizes = target.graph.nvertices, len(target.graph.edges), target.threshold
            if 0 in widths:
                assert sizes == (0, 0, 1)
            else:
                copies = factor or 1
                expected_edges = sum(comb(d * copies, 2) + (
                    d if factor is None else copies * d * (d + 1) // 2) for d in widths)
                assert sizes == (2 * n + copies * sum(widths), n + expected_edges, n + len(widths))
            for w in worlds:
                encoded = encode(w)
                assert target.accepts(encoded)
                assert tuple(encoded[2 * i + 1] for i in range(n)) == w
            if target.graph.nvertices <= 18:
                full_profiles += 1
                found = dict.fromkeys(worlds, 0)
                for w in enumerate_independent(target):
                    assert target.accepts(w)
                    decoded = tuple(w[2 * i + 1] for i in range(n))
                    found[decoded] += 1
                    if factor == 1:
                        assert encode(decoded) == w
                for count in found.values():
                    assert count == factor ** len(widths) if factor is not None else count > 0
                if factor == 2 and widths and worlds:
                    assert sum(found.values()) > len(worlds)
                    strict += 1
                if factor is None and found and any(c > 1 for c in found.values()):
                    decisions += 1
        profiles += 1
    assert strict and decisions and saved
    print(f"{profiles} sources, {full_profiles} all-target profiles, {saved} strict graph savings, "
          f"{strict} positive strict-factor profiles, {decisions} positive decision-overcount profiles")
    print(f"Uniform-cube minima checked at 9 width/factor pairs. Peak bytes {peak_memory()}.")


if __name__ == "__main__":
    main()
