"""Reference checks for the minimum ordered pair attachment layout."""

from itertools import product

from np.encodings.graph_anchors import ordered_attachments as attachments
from np.families.csp import FiniteCSP
from np.families.graph_maps import GraphMapping, KINDS, models
from np.graphs import Graph
from np.transforms.graph_maps import _active_view, _assignment_entries, _locally_false, csp_to_typed_map, typed_data


def indexed_reference(p, mode):
    """Reproduce the former layout for proof and size comparisons."""
    if _locally_false(p):
        return GraphMapping(Graph(1, (), True), Graph(0, (), True), mode), lambda w: ()

    def indexed_pairs(n, c):
        return n + c + 3, tuple((i, i + 3) for i in range(n + c))

    core = _active_view(p)
    pattern, host, blocks, anchors = typed_data(core, indexed_pairs)

    def encode(w):
        return anchors + tuple(block[i] for block, i in zip(blocks, _assignment_entries(core, w), strict=True))

    return GraphMapping(pattern, host, mode), encode


def change_anchors(p, reference):
    """Share anchors in an ordinary incidence graph pair for comparison."""
    if _locally_false(p):
        return reference, 0, 0
    core = _active_view(p)
    variables, tables = len(core.domains), len(core.tables)
    if variables + tables <= 1:
        return reference, 0, 0
    old_order = variables + tables + 3
    order, pairs = attachments(variables, tables)
    delta = order - old_order
    blocks = (tuple(len(d) for d in core.domains) + tuple(len(rows) for _, rows in core.tables))

    def reshape(graph, block_sizes):
        edges = [(i, i + 1) for i in range(order - 1)]
        vertex = order
        for (start, finish), size in zip(pairs, block_sizes, strict=True):
            for label in range(vertex, vertex + size):
                edges.extend(((start, label), (label, finish)))
            vertex += size
        edges.extend((u + delta, v + delta) for u, v in graph.edges if min(u, v) >= old_order)
        return Graph(vertex, tuple(edges), True)

    pattern = reshape(reference.pattern, (1,) * len(pairs))
    host = reshape(reference.host, blocks)
    return GraphMapping(pattern, host, reference.kind), order, old_order


def verify():
    candidates = [
        tuple((a, b) for a in range(order) for b in range(a + 3, order))
        for order in range(3, 24)
    ]
    for variables, tables in product(range(33), repeat=2):
        order, pairs = attachments(variables, tables)
        assert len(pairs) == len(set(pairs)) == variables + tables
        assert all(0 <= a <= b - 3 < b < order for a, b in pairs)
        assert all(a < b for a, _ in pairs[:variables] for b, _ in pairs[variables:])
        expected = next(
            order for order, pool in enumerate(candidates, start=3)
            if any(sum(a < cut for a, _ in pool) >= variables
                   and sum(a >= cut for a, _ in pool) >= tables for cut in range(order))
        )
        assert order == expected <= variables + tables + 3

    booleans = tuple(product((0, 1), repeat=3))
    examples = [
        FiniteCSP(((0, 1),) * 3, (((0, 1, 2), tuple(
            row for i, row in enumerate(booleans) if mask & (1 << i))),))
        for mask in range(256)
    ]
    examples.extend((
        FiniteCSP((), ()),
        FiniteCSP(((),), ()),
        FiniteCSP(((4, 9),), ()),
        FiniteCSP(((0, 1),) * 3, (((0, 1), ((0, 0), (1, 1))), ((1, 2), ((0, 1), (1, 0))))),
        FiniteCSP(((0, 1),), (((0,), ((0,),)), ((0,), ((1,),)))),
    ))
    strict = 0
    for p in examples:
        source = tuple(w for w in product(*p.domains) if p.accepts(w))
        for mode in KINDS:
            reference, encode = indexed_reference(p, mode)
            q, new_anchors, old_anchors = change_anchors(p, reference)
            registered = csp_to_typed_map(p, target_id=mode)
            assert q == registered.target
            delta = new_anchors - old_anchors
            strict += delta < 0
            expected = {tuple(range(new_anchors)) + tuple(
                label + delta for label in encode(w)[old_anchors:]) for w in source}
            assert len(expected) == len(source)
            assert set(models(q)) == expected
            assert {registered.encode(w) for w in source} == expected
            for g, old in ((q.pattern, reference.pattern), (q.host, reference.host)):
                assert g.nvertices - old.nvertices == len(g.edges) - len(old.edges) == delta
    return {"capacity_profiles": 33**2, "graph_profiles": len(examples) * len(KINDS),
            "strictly_smaller_profiles": strict}


if __name__ == "__main__":
    import json

    print(json.dumps(verify()))
