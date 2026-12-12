"""Functional deletion verifiers, bounded cycle enumeration and cover views."""

from functools import lru_cache
from itertools import combinations
from np.families.deletion_views import checked_clique_partition, cover_view
from np.families.independent_sets import indices as bit_indices
from .logic import Logic
from .cardinality import upper, choose, ENCODINGS

GRAPH_ENCODINGS = ("auto", "cycles", "reachability")


@lru_cache(64)
def cycle_clauses(graph, kind):
    n = graph.nvertices
    adj = [[] for _ in range(n)]
    for j, (a, b) in enumerate(graph.edges):
        adj[a].append((b, j))
        if not graph.directed:
            adj[b].append((a, j))
    limit = max(64, 4 * (n + len(graph.edges) + 1) ** 2)
    steps = 0
    found = set()
    for start in range(n):
        path = [start]
        used = {start}
        arcs = []
        stack = [iter(adj[start])]
        while stack:
            edge = next(stack[-1], None)
            if edge is None:
                stack.pop()
                used.remove(path.pop())
                if arcs:
                    arcs.pop()
                continue
            steps += 1
            if steps > limit:
                return None
            w, j = edge
            if w == start:
                if len(path) < (2 if graph.directed else 3):
                    continue
                if kind == "odd-cycle-transversal" and len(path) % 2 == 0:
                    continue
                slots = arcs + [j] if kind == "directed-feedback-arc-set" else path
                found.add(tuple(sorted(slots)))
            elif w > start and w not in used:
                used.add(w)
                path.append(w)
                arcs.append(j)
                stack.append(iter(adj[w]))
    minimal = []
    for row in sorted(found, key=lambda row: (len(row), row)):
        if not any(set(old) <= set(row) for old in minimal):
            minimal.append(row)
    return tuple(minimal)


def warshall(logic, relation):
    n = len(relation)
    for k in range(n):
        old = relation
        relation = tuple(
            tuple(
                logic.or_(old[i][j], logic.and_(old[i][k], old[k][j])) for j in range(n)
            )
            for i in range(n)
        )
    return relation


def directed(logic, p, var):
    n = p.graph.nvertices
    relation = [[logic.false] * n for _ in range(n)]
    for j, (a, b) in enumerate(p.graph.edges):
        relation[a][b] = -var(j) if p.arcs else logic.and_(-var(a), -var(b))
    reach = warshall(logic, tuple(tuple(row) for row in relation))
    for v in range(n):
        logic.clause((-reach[v][v],))


def forest(logic, p, var):
    n = p.graph.nvertices
    relation = {(a, b): logic.false for a, b in combinations(range(n), 2)}

    def entry(old, a, b):
        return logic.true if a == b else old[tuple(sorted((a, b)))]

    for u, v in p.graph.edges:
        present = logic.and_(-var(u), -var(v))
        logic.clause((-present, -entry(relation, u, v)))
        old = relation
        relation = {}
        for a, b in combinations(range(n), 2):
            crossing = logic.or_(
                logic.and_(entry(old, a, u), entry(old, v, b)),
                logic.and_(entry(old, a, v), entry(old, u, b)),
            )
            relation[a, b] = logic.or_(old[a, b], logic.and_(present, crossing))


def bipartite(logic, p, var):
    n = 2 * p.graph.nvertices
    relation = {(a, b): logic.false for a, b in combinations(range(n), 2)}
    for a, b in p.graph.edges:
        present = logic.and_(-var(a), -var(b))
        for parity in (0, 1):
            key = tuple(sorted((2 * a + parity, 2 * b + 1 - parity)))
            relation[key] = present
    for k in range(n):
        old = relation

        def entry(a, b):
            return logic.true if a == b else old[tuple(sorted((a, b)))]

        relation = {
            (a, b): logic.or_(old[a, b], logic.and_(entry(a, k), entry(k, b)))
            for a, b in combinations(range(n), 2)
        }
    for v in range(p.graph.nvertices):
        logic.clause((-relation[2 * v, 2 * v + 1],))


@lru_cache(128)
def graph_choice(p, width_three, cardinality_encoding):
    if cycle_clauses(p.graph, p.kind) is None:
        return "reachability"
    from .functional import ArithmeticCircuit

    costs = []
    for name in ("cycles", "reachability"):
        c, _, _ = plan(
            p,
            ArithmeticCircuit,
            width_three=width_three,
            cardinality_encoding=cardinality_encoding,
            graph_encoding=name,
        )
        q = c.parameters
        costs.append(((q["L"], q["n"], q["m"], q["k"]), name))
    return min(costs)[1]


def plan(
    p, backend, *, width_three=False, cardinality_encoding="auto", graph_encoding="auto"
):
    if cardinality_encoding not in ENCODINGS or graph_encoding not in GRAPH_ENCODINGS:
        raise ValueError("unknown deletion encoding")
    s = p.slots

    def constant(truth, known):
        c = backend(0, constant=False, width_three=width_three)
        if not truth:
            c.clause(())
        return c, lambda w: (), lambda w: known

    if p.threshold < 0:
        return constant(False, ())
    if not s:
        return constant(True, ())
    if p.threshold == 0:
        return constant(p.accepts((False,) * s), (False,) * s)
    good = p.accepts((False,) * s)
    view = None if good else cover_view(p)
    retained = tuple(range(s))
    partition = ()
    tight = False
    checked = None if view is None else checked_clique_partition(view.conflicts)
    if checked is not None:
        partition, _ = checked
        lower = len(view.original) - len(partition)
        if lower > p.threshold:
            return constant(False, ())
        if lower == p.threshold:
            tight = True
            retained = view.original
            from np.families.cover_tables import recognize

            tables = recognize(view, partition)
            if tables is not None:
                c = backend(len(tables.pairs), constant=False, width_three=width_three)
                for row in tables.clauses:
                    c.clause(row)
                return c, tables.encode, tables.decode
    indices = {v: i + 1 for i, v in enumerate(retained)}
    var = lambda v: indices[v]
    n = len(retained)
    clauses = ()
    reach = False
    if not good:
        if view:
            clauses = tuple((view.original[a], view.original[b]) for a, b in view.edges)
        else:
            name = (
                graph_choice(p, width_three, cardinality_encoding)
                if graph_encoding == "auto"
                else graph_encoding
            )
            clauses = cycle_clauses(p.graph, p.kind) if name == "cycles" else None
            reach = clauses is None
    name = (
        None
        if tight or p.threshold >= n
        else choose(n, p.threshold, width_three, cardinality_encoding)
    )
    need_logic = reach or name not in (None, "direct")
    c = backend(n, constant=need_logic, width_three=width_three)
    if need_logic:
        logic = Logic(c)
        upper(logic, tuple(range(1, n + 1)), p.threshold, encoding=cardinality_encoding)
    elif name == "direct":
        for group in combinations(range(1, n + 1), p.threshold + 1):
            c.clause(tuple(-v for v in group))
    if tight:
        for group in partition:
            c.clause(tuple(-var(view.original[i]) for i in bit_indices(group)))
    if reach:
        if p.graph.directed:
            directed(logic, p, var)
        elif p.kind == "feedback-vertex-set":
            forest(logic, p, var)
        else:
            bipartite(logic, p, var)
    else:
        for row in clauses:
            c.clause(tuple(var(v) for v in row))

    def encode(w):
        return tuple(w[v] for v in retained)

    def decode(w):
        result = [False] * s
        for v, value in zip(retained, w):
            result[v] = bool(value)
        return tuple(result)

    return c, encode, decode
