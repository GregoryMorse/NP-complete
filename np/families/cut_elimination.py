"""Checked parity bounds and exact bucket elimination on cut path boundaries."""

from dataclasses import dataclass
from itertools import product
from .factor_engine import Factor, maximize


class Parities:
    def __init__(self, vertices):
        self.parent = {v: v for v in vertices}
        self.offset = {v: 0 for v in vertices}

    def find(self, v):
        path = []
        root = v
        while self.parent[root] != root:
            path.append(root)
            root = self.parent[root]
        offset = 0
        for node in reversed(path):
            offset ^= self.offset[node]
            self.parent[node] = root
            self.offset[node] = offset
        return root, self.offset[v]

    def unite(self, a, b, parity):
        ra, pa = self.find(a)
        rb, pb = self.find(b)
        if ra == rb:
            return (pa ^ pb) == parity, False
        lower, higher = sorted((ra, rb))
        self.parent[higher] = lower
        self.offset[higher] = pa ^ pb ^ parity
        return True, True


@dataclass(frozen=True)
class BoundaryMaximum:
    maximum: object
    vertices: tuple
    roots: dict
    offsets: dict

    def junction_assignments(self):
        if self.maximum is None:
            return
        for assignment in self.maximum.assignments():
            yield {
                v: bool(assignment[self.roots[v]] ^ self.offsets[v])
                for v in self.vertices
            }


def boundary_maximum(problem, junctions, modules, *, max_width=14):
    """None means width cap; a result with maximum=None proves infeasibility."""
    parity = Parities(junctions)
    pairs = {}
    constant = 0
    for path in modules:
        a, b = path[0], path[-1]
        d = len(path) - 1
        same = d - (d & 1)
        different = d - (1 - (d & 1))
        if a == b:
            constant += same
            continue
        edge = tuple(sorted((a, b)))
        scores = pairs.setdefault(edge, [0, 0])
        scores[0] += same
        scores[1] += different
    while True:
        grouped = {}
        fixed_score = constant
        for (a, b), (same, different) in pairs.items():
            ra, pa = parity.find(a)
            rb, pb = parity.find(b)
            if ra == rb:
                fixed_score += (same, different)[pa ^ pb]
                continue
            if pa ^ pb:
                same, different = different, same
            scores = grouped.setdefault(tuple(sorted((ra, rb))), [0, 0])
            scores[0] += same
            scores[1] += different
        upper = fixed_score + sum(max(scores) for scores in grouped.values())
        if upper < problem.threshold:
            return BoundaryMaximum(None, junctions, {}, {})
        merged = False
        for (a, b), (same, different) in grouped.items():
            if upper - abs(same - different) < problem.threshold:
                valid, changed = parity.unite(a, b, int(different > same))
                if not valid:
                    return BoundaryMaximum(None, junctions, {}, {})
                merged |= changed
        if not merged:
            break
    roots = {}
    offsets = {}
    for v in junctions:
        roots[v], offsets[v] = parity.find(v)
    fixed = {roots[0]: offsets[0]}
    tables = {}
    for path in modules:
        a, b = path[0], path[-1]
        d = len(path) - 1
        scope = tuple(sorted({roots[a], roots[b]} - set(fixed)))
        table = tables.setdefault(
            scope, {values: (0, 1) for values in product((0, 1), repeat=len(scope))}
        )
        for values in tuple(table):
            assignment = fixed | dict(zip(scope, values))
            different = (
                assignment[roots[a]] ^ offsets[a] ^ assignment[roots[b]] ^ offsets[b]
            )
            mismatch = different != (d & 1)
            score = d - int(mismatch)
            ways = d if mismatch else 1
            old_score, old_ways = table[values]
            table[values] = (old_score + score, old_ways * ways)
    factors = [Factor(scope, table) for scope, table in tables.items()]
    result = maximize(set(roots.values()), factors, fixed=fixed, max_width=max_width)
    if result is None:
        return None
    return BoundaryMaximum(result, junctions, roots, offsets)


def count_if_tight(problem):
    if problem.threshold <= 0:
        return 1 << max(0, problem.graph.nvertices - 1)
    if not problem.graph.nvertices:
        return 0
    from .cut_paths import path_modules

    junctions, modules = path_modules(problem.graph)
    result = boundary_maximum(problem, junctions, modules)
    if result is None:
        return None
    if result.maximum is None or result.maximum.score < problem.threshold:
        return 0
    return result.maximum.count if result.maximum.score == problem.threshold else None
