"""Direct coloring constructions with explicit witness contracts."""

from itertools import combinations
from np.classic import _reduction
from np.graphs import Graph
from np.families.models import Coloring
from np.reductions import Reduction


OR_EDGES = ((0, 6), (1, 7), (3, 6), (3, 7), (4, 8), (5, 7), (5, 8), (6, 7), (7, 8))


OR_HELPERS = {
    (False, False): (1, 2, 1),
    (False, True): (1, 2, 0),
    (True, False): (2, 0, 2),
    (True, True): (2, 0, 2),
}


def palette_construction(p):
    """Shared physical graph and witness maps, independent of output model."""
    if any(not cl for cl in p.clauses):
        graph = Graph(4, tuple(combinations(range(4), 2)), False)
        build = lambda w: ()
    else:
        edges = [(0, 1), (0, 2), (1, 2)] + [(2, 3 + i) for i in range(p.nvars)]
        next_v = 3 + p.nvars
        negative = {}
        gates = []
        for i in sorted({abs(x) for cl in p.clauses for x in cl if x < 0}):
            negative[i] = next_v
            next_v += 1
            edges.extend(((2, negative[i]), (3 + i - 1, negative[i])))
        for clause in p.clauses:
            wires = [3 + x - 1 if x > 0 else negative[-x] for x in clause]
            a = wires[0]
            for b in wires[1:]:
                z = next_v
                next_v += 4
                mapping = (0, 1, 2, a, b, z, z + 1, z + 2, z + 3)
                edges.append((2, z))
                edges.extend((mapping[x], mapping[y]) for x, y in OR_EDGES)
                gates.append((a, b, z))
                a = z
            edges.append((0, a))
        graph = Graph(next_v, tuple(edges), False)

        def build(w):
            values = [0, 1, 2] + [int(b) for b in w]
            for i in sorted(negative):
                values.append(int(not w[i - 1]))
            for a, b, z in gates:
                x, y = bool(values[a]), bool(values[b])
                assert z == len(values)
                values.extend((int(x or y),) + OR_HELPERS[x, y])
            return tuple(values)

    def decode(w):
        palette = {w[i]: i for i in range(3)}
        return tuple(palette[w[3 + i]] == 1 for i in range(p.nvars))

    return graph, build, decode


def sat_to_coloring(p, *, source_id="sat", target_id="normalized-3-coloring"):
    from np.lab import relation_ids

    if source_id not in relation_ids(p):
        raise ValueError("SAT source ID does not match the supplied relation")
    raw = target_id in ("graph-coloring", "3-coloring")
    anchored = target_id.startswith("anchored-")
    graph, build, decode = palette_construction(p)
    fixed = ((0, 0), (1, 1), (2, 2)) if anchored else ()
    out = Coloring(graph, 3, fixed, target_id)
    if not raw:
        return _reduction(
            "sat_to_coloring",
            p,
            out,
            source_id,
            target_id,
            build,
            decode,
            source_id=source_id,
            target_id=target_id,
        )

    def encode(w):
        if not p.accepts(w):
            raise ValueError("invalid source witness")
        return build(w)

    def checked_decode(w):
        if not out.accepts(w):
            raise ValueError("invalid target coloring")
        result = decode(w)
        if not p.accepts(result):
            raise AssertionError("invalid decoded coloring")
        return result

    entry = dict(
        id="sat_to_coloring",
        source=source_id,
        target=target_id,
        function="sat_to_coloring",
        options=dict(source_id=source_id, target_id=target_id),
        counting="constant_factor",
    )
    return Reduction(
        "sat_to_coloring",
        source_id,
        target_id,
        p,
        out,
        "constant_factor",
        out.size,
        checked_decode,
        encode,
        dict(
            classic_entry=entry,
            count_factor=6,
            fiber_law="every source assignment has six palette permutations",
        ),
    )


def color_inclusion(p, *, target_id):
    out = Coloring(p.graph, p.colors, p.fixed, target_id)
    return _reduction(
        "color_inclusion", p, out, p.kind, target_id, tuple, tuple, target_id=target_id
    )
