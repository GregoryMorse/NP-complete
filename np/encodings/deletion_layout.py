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


@dataclass(frozen=True)
class TaggedArcLayout:
    layout: DeletionLayout
    switches: tuple[tuple[int, int, int, int], ...]

    @property
    def factor(self):
        return 1 << len(self.switches)

    def encode(self, cover, tag):
        if type(tag) is not int or not 0 <= tag < self.factor:
            raise ValueError('tag outside fiber range')
        word = list(self.layout.extend(cover))
        for i, (a, b, outward_a, outward_b) in enumerate(self.switches):
            if tag & (1 << i):
                word[outward_a], word[outward_b] = word[a], word[b]
                word[a] = word[b] = False
        return tuple(word)

    def decode(self, deletion):
        word = list(deletion)
        tag = 0
        for i, (a, b, outward_a, outward_b) in enumerate(self.switches):
            if word[outward_a] or word[outward_b]:
                word[a], word[b] = word[outward_a], word[outward_b]
                tag |= 1 << i
        return self.layout.restrict(word), tag


def isolated_pairs(graph):
    adjacency = graph.adjacency
    return tuple((a, b) for a, b in graph.edges if len(adjacency[a]) == len(adjacency[b]) == 1)


def from_local_tuple_layout(layout, kind, *, double_isolated=True):
    """Emit positive cover bundles, doubling isolated pairs for exact counting."""
    graph = layout.graph
    budget = graph.nvertices - layout.independent_bound
    doubled = (
        set(isolated_pairs(graph))
        if double_isolated and budget >= 0 and kind != 'directed-feedback-vertex-set'
        else ()
    )
    return emit_cover_layout(graph, budget, kind, doubled)


def repair_cover(graph, selected):
    """Select the first endpoint of every edge uncovered by the original mask."""
    additional = {a for a, b in graph.edges if not (selected[a] or selected[b])}
    return tuple(bit or v in additional for v, bit in enumerate(selected))


def from_local_tuples_with_arc_division(layout, *, doubled=()):
    """Use one tag per thin isolated pair in the tight local tuple layout."""
    graph = layout.graph
    budget = graph.nvertices - layout.independent_bound
    doubled = frozenset(doubled)
    emitted = emit_cover_layout(graph, budget, 'directed-feedback-arc-set', doubled)
    if budget < 0:
        return TaggedArcLayout(emitted, ())
    slots = {arc: i for i, arc in enumerate(emitted.target.graph.edges)}
    switches = tuple(
        (emitted.core_slots[a], emitted.core_slots[b], slots[2 * a + 1, 2 * b], slots[2 * b + 1, 2 * a])
        for a, b in isolated_pairs(graph) if (a, b) not in doubled
    )
    return TaggedArcLayout(emitted, switches)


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
