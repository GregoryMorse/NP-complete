"""Small obstruction bundles for a vertex-cover instance with a tight budget."""

from np.encodings.deletion_layout import emit_cover_layout, from_local_tuples_with_arc_division


def from_cover(graph, budget, kind, *, exact=True):
    """Use bounded cover words as deletion witnesses.

    Exactness for the three bundle constructions assumes every base cover
    has size at least the budget. Decision equivalence holds without that
    promise. The bidirected construction is always exact.
    """
    doubled = set(graph.edges) if exact and budget > 0 else set()
    return emit_cover_layout(graph, budget, kind, doubled)


def repair_cover(graph, selected):
    """Extend the core word by at most one endpoint per uncovered edge."""
    result = list(selected)
    for a, b in graph.edges:
        if not selected[a] and not selected[b]:
            result[a] = True
    return tuple(result)
