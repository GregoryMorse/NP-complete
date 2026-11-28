"""Direct steiner constructions with explicit witness contracts."""

from np.classic import _reduction
from np.graphs import Graph
from np.families.models import SteinerTree, width


def exact_to_steiner(p):
    u, t = p.universe, len(p.sets)
    edges = []
    cost = {}
    for j, row in enumerate(p.sets):
        edge = (0, 1 + j)
        edges.append(edge)
        cost[edge] = len(row)
        for element in row:
            edge = (1 + j, 1 + t + element)
            edges.append(edge)
            cost[edge] = u + 1
    graph = Graph(1 + t + u, tuple(edges), False)
    weights = tuple(cost[e] for e in graph.edges)
    budget = u * (u + 2)
    out = SteinerTree(
        graph,
        weights,
        (0,) + tuple(range(1 + t, 1 + t + u)),
        budget,
        width(weights),
        width((budget,)),
    )

    def encode(w):
        return tuple(w[(a - 1) if a else b - 1] for a, b in graph.edges)

    def decode(w):
        selected = {
            b - 1 for (a, b), chosen in zip(graph.edges, w) if a == 0 and chosen
        }
        return tuple(j in selected for j in range(t))

    return _reduction(
        "exact_to_steiner", p, out, "exact-cover", "steiner-tree", encode, decode
    )
