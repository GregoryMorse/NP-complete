"""Small obstruction bundles for a vertex-cover instance with a tight budget."""

from dataclasses import dataclass

from np.encodings.deletion_layout import DeletionLayout, emit_cover_layout, isolated_pairs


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


def from_cover(graph, budget, kind, *, exact=True):
    """Use bounded cover words as deletion witnesses.

    Exactness for the three bundle constructions assumes every base cover
    has size at least the budget. Decision equivalence holds without that
    promise. The bidirected construction is always exact.
    """
    doubled = set(graph.edges) if exact and budget > 0 else set()
    return emit_cover_layout(graph, budget, kind, doubled)


def from_local_tuples_with_arc_division(layout, *, doubled=()):
    graph = layout.graph
    budget = graph.nvertices - layout.independent_bound
    doubled = frozenset(doubled)
    emitted = emit_cover_layout(graph, budget, 'directed-feedback-arc-set', doubled)
    slots = {arc: i for i, arc in enumerate(emitted.target.graph.edges)}
    switches = tuple(
        (emitted.core_slots[a], emitted.core_slots[b], slots[2 * a + 1, 2 * b], slots[2 * b + 1, 2 * a])
        for a, b in isolated_pairs(graph) if (a, b) not in doubled
    )
    return TaggedArcLayout(emitted, switches)


def repair_cover(graph, selected):
    """Extend the core word by at most one endpoint per uncovered edge."""
    result = list(selected)
    for a, b in graph.edges:
        if not selected[a] and not selected[b]:
            result[a] = True
    return tuple(result)
