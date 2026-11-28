"""Incidence/intersection bridges and a raw exact-one/perfect-3DM bijection."""

from itertools import combinations
from collections import defaultdict
from np.classic import ExactCover, VertexSubset, _ilp, _reduction
from np.graphs import Graph
from np.families.set_matching import (
    SetPacking,
    ExactThreeCover,
    ThreeMatching,
    PerfectThreeMatching,
)
from np.encodings.set_cnf import plan as exact_one_plan


def _intersection(rows):
    columns = {}
    for j, row in enumerate(rows):
        for element in row:
            columns.setdefault(element, []).append(j)
    edges = set()
    for column in columns.values():
        edges.update(combinations(column, 2))
    return tuple(sorted(edges))


def packing_to_independent(p):
    target = VertexSubset(
        Graph(len(p.sets), _intersection(p.sets), False), p.threshold, "independent-set"
    )
    return _reduction(
        "packing_to_independent",
        p,
        target,
        "set-packing",
        "independent-set",
        tuple,
        tuple,
    )


def independent_to_packing(p):
    incident = [[] for _ in range(p.graph.nvertices)]
    for j, (a, b) in enumerate(p.graph.edges):
        incident[a].append(j)
        incident[b].append(j)
    rows = tuple(tuple(row) for row in incident)
    target = SetPacking(len(p.graph.edges), rows, p.threshold)
    return _reduction(
        "independent_to_packing",
        p,
        target,
        "independent-set",
        "set-packing",
        tuple,
        tuple,
    )


def x3c_to_exact(p):
    target = ExactCover(p.universe, p.sets)
    return _reduction("x3c_to_exact", p, target, "x3c", "exact-cover", tuple, tuple)


def x3c_to_cnf(p, *, width_three=False, encoding="auto"):
    c = exact_one_plan(p, width_three=width_three, encoding=encoding)
    return _reduction(
        "x3c_to_cnf",
        p,
        c.finish(),
        "x3c",
        "3sat" if width_three else "sat",
        c.evaluate,
        lambda w: w[: len(p.sets)],
        width_three=width_three,
        encoding=encoding,
    )


def perfect_matching_to_x3c(p):
    if not isinstance(p, PerfectThreeMatching):
        raise ValueError("perfect matching source required")
    target = ExactThreeCover(p.universe, p.sets)
    return _reduction("perfect_matching_to_x3c", p, target, p.kind, "x3c", tuple, tuple)


def perfect_to_matching(p):
    if not isinstance(p, PerfectThreeMatching):
        raise ValueError("perfect matching source required")
    target = ThreeMatching(p.part_sizes, p.triples, p.part_size)
    return _reduction(
        "perfect_to_matching", p, target, p.kind, target.kind, tuple, tuple
    )


def matching_to_packing(p, *, source_id):
    target = SetPacking(p.universe, p.sets, p.threshold)
    return _reduction(
        "matching_to_packing",
        p,
        target,
        source_id,
        target.kind,
        tuple,
        tuple,
        source_id=source_id,
    )


def x3c_to_packing(p):
    target = SetPacking(p.universe, p.sets, p.universe // 3)
    return _reduction("x3c_to_packing", p, target, p.kind, target.kind, tuple, tuple)


def set_relation_to_ilp(p, *, source_id):
    rows, rhs = [], []
    subsets = p.sets
    n = len(subsets)
    columns = defaultdict(list)
    for j, subset in enumerate(subsets):
        for i in subset:
            columns[i].append(j)
    exact = isinstance(p, (ExactThreeCover, PerfectThreeMatching))
    impossible = (len(columns) != p.universe) if exact else p.threshold > n
    if impossible:
        target = _ilp(0, [()], [-1])
    else:
        for support in sorted({tuple(column) for column in columns.values()}):
            chosen = set(support)
            row = [int(j in chosen) for j in range(n)]
            if len(support) >= 2:
                rows.append(row)
                rhs.append(1)
            if exact:
                rows.append([-x for x in row])
                rhs.append(-1)
        if not exact and p.threshold > 0:
            rows.append([-1] * n)
            rhs.append(-p.threshold)
        target = _ilp(n, rows, rhs)
    return _reduction(
        "set_relation_to_ilp",
        p,
        target,
        source_id,
        "binary-ilp",
        (lambda w: ()) if impossible else tuple,
        (lambda w: ()) if impossible else tuple,
        source_id=source_id,
    )


def exact_one_to_perfect_matching(p, *, source_id):
    if not p.exact_one:
        raise ValueError("exact-one source required")
    occurrences = tuple(
        (j, literal) for j, row in enumerate(p.clauses) for literal in row
    )
    groups = [[] for _ in range(p.nvars)]
    for i, (_, literal) in enumerate(occurrences):
        groups[abs(literal) - 1].append(i)
    unused = tuple(v for v, group in enumerate(groups) if not group)
    m, I = len(p.clauses), len(occurrences)
    q = I + m + 2 * len(unused)
    successors = {
        a: group[(j + 1) % len(group)] for group in groups for j, a in enumerate(group)
    }
    triples = []
    for i, (j, literal) in enumerate(occurrences):
        yes, no = (j, m + i) if literal > 0 else (m + i, j)
        triples.extend(((yes, i, i), (no, i, successors[i])))
    triples.extend((m + i, I + j, I + j) for i, (j, _) in enumerate(occurrences))
    for index, _ in enumerate(unused):
        s = I + m + 2 * index
        triples.extend(
            ((s, s, s), (s + 1, s + 1, s + 1), (s, s + 1, s + 1), (s + 1, s, s))
        )
    target = PerfectThreeMatching(q, tuple(triples))

    def encode(w):
        answer = []
        for _, literal in occurrences:
            truth = w[abs(literal) - 1]
            answer.extend((truth, not truth))
        answer.extend(
            w[abs(literal) - 1] == (literal > 0) for _, literal in occurrences
        )
        for v in unused:
            answer.extend((not w[v], not w[v], w[v], w[v]))
        return tuple(answer)

    def decode(w):
        answer = [None] * p.nvars
        for v, group in enumerate(groups):
            if group:
                answer[v] = w[2 * group[0]]
        for index, v in enumerate(unused):
            answer[v] = w[3 * I + 4 * index + 2]
        return tuple(answer)

    return _reduction(
        "exact_one_to_perfect_matching",
        p,
        target,
        source_id,
        target.kind,
        encode,
        decode,
        source_id=source_id,
    )
