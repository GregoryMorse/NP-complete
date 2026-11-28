"""Graph deletion layouts that retain the ordinary vertex-cover bits."""

from dataclasses import dataclass

from np.families.deletions import GraphDeletion, KINDS
from np.graphs import Graph


@dataclass(frozen=True)
class DeletionLayout:
    target: GraphDeletion
    core_slots: tuple[int, ...]

    def extend(self, cover):
        deletion = [False] * self.target.slots
        for slot, selected in zip(self.core_slots, cover, strict=True):
            deletion[slot] = selected
        return tuple(deletion)

    def restrict(self, deletion):
        return tuple(deletion[slot] for slot in self.core_slots)


def isolated_pairs(graph):
    adjacency = graph.adjacency
    return tuple((a, b) for a, b in graph.edges if len(adjacency[a]) == len(adjacency[b]) == 1)


def from_local_tuple_layout(layout, kind):
    """Use a second copy only on the isolated unused-variable pairs."""
    graph = layout.graph
    budget = graph.nvertices - layout.independent_bound
    doubled = set(isolated_pairs(graph)) if budget >= 0 and kind != 'directed-feedback-vertex-set' else ()
    return emit_cover_layout(graph, budget, kind, doubled)


def emit_cover_layout(graph, budget, kind, doubled):
    if graph.directed or kind not in KINDS:
        raise ValueError('expected an undirected base graph and a deletion relation')
    n = graph.nvertices
    if budget < 0:
        target = GraphDeletion(Graph(0, (), kind.startswith('directed-')), -1, kind)
        return DeletionLayout(target, ())

    if kind == 'directed-feedback-vertex-set':
        arcs = tuple(arc for a, b in graph.edges for arc in ((a, b), (b, a)))
        return DeletionLayout(GraphDeletion(Graph(n, arcs, True), budget, kind), tuple(range(n)))

    if kind == 'directed-feedback-arc-set':
        designation = tuple((2 * v, 2 * v + 1) for v in range(n))
        arcs = list(designation)
        order = 2 * n
        for a, b in graph.edges:
            for u, v in ((a, b), (b, a)):
                start, end = 2 * u + 1, 2 * v
                arcs.append((start, end))
                if (a, b) in doubled:
                    arcs.extend(((start, order), (order, end)))
                    order += 1
        result = Graph(order, tuple(arcs), True)
        arc_slots = {arc: i for i, arc in enumerate(result.edges)}
        return DeletionLayout(GraphDeletion(result, budget, kind), tuple(arc_slots[a] for a in designation))

    edges = list(graph.edges)
    order = n
    for a, b in graph.edges:
        for _ in range(1 + ((a, b) in doubled)):
            edges.extend(((a, order), (b, order)))
            order += 1
    return DeletionLayout(GraphDeletion(Graph(order, tuple(edges), False), budget, kind), tuple(range(n)))
