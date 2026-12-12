"""Direct domination constructions with explicit witness contracts."""

from np.classic import _reduction
from np.graphs import Graph
from np.set_cover import BoundedSetSystem, minimal_obligations
from np.families.models import DominatingSet


def sat_to_dominating(p, *, source_id="sat"):
    n = p.nvars
    edges = []
    for i in range(n):
        f, t, a, b = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        edges.extend(((f, t), (f, a), (f, b), (t, a), (t, b)))
    for j, clause in enumerate(p.clauses):
        edges.extend((4 * (abs(x) - 1) + int(x > 0), 4 * n + j) for x in set(clause))
    out = DominatingSet(Graph(4 * n + len(p.clauses), tuple(edges), False), n)

    def encode(w):
        return tuple(
            v % 4 == int(w[v // 4]) if v < 4 * n else False
            for v in range(out.graph.nvertices)
        )

    return _reduction(
        "sat_to_dominating",
        p,
        out,
        source_id,
        "dominating-set",
        encode,
        lambda w: tuple(w[4 * i + 1] for i in range(n)),
        source_id=source_id,
    )


def dominating_to_cover(p, *, compact=False):
    neighborhoods = tuple((v,) + adj for v, adj in enumerate(p.graph.adjacency))
    if compact:
        supports = minimal_obligations(neighborhoods)
        rows = [[] for _ in neighborhoods]
        for obligation, support in enumerate(supports):
            for vertex in support:
                rows[vertex].append(obligation)
        out = BoundedSetSystem(len(supports), rows, p.threshold, "set-cover")
    else:
        out = BoundedSetSystem(p.graph.nvertices, neighborhoods, p.threshold, "set-cover")
    return _reduction(
        "dominating_to_cover", p, out, "dominating-set", "set-cover", tuple, tuple, compact=compact
    )
