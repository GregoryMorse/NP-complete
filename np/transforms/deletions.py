"""Raw witness bijections into graph deletion, and functional outgoing CNF."""

from np.classic import _reduction
from np.graphs import Graph
from np.circuits import CircuitCNF
from np.families.deletions import GraphDeletion, KINDS
from np.encodings.local_tuples import build as tuple_layout
from np.encodings.deletion_layout import from_local_tuple_layout
from np.encodings.deletion_cnf import plan


def cover_to_directed_deletion(p):
    target = GraphDeletion(
        Graph(
            p.graph.nvertices,
            tuple(arc for a, b in p.graph.edges for arc in ((a, b), (b, a))),
            True,
        ),
        p.threshold,
        "directed-feedback-vertex-set",
    )
    return _reduction(
        "cover_to_directed_deletion",
        p,
        target,
        "vertex-cover",
        target.kind,
        tuple,
        tuple,
    )


def threecnf_to_deletion(p, *, target_id="feedback-vertex-set"):
    if target_id not in KINDS:
        raise ValueError("unknown deletion target")
    layout = tuple_layout(p)
    emitted = from_local_tuple_layout(layout, target_id)

    def encode(w):
        return emitted.extend(tuple(not b for b in layout.encode(w)))

    def decode(w):
        return layout.decode(tuple(not b for b in emitted.restrict(w)))

    return _reduction(
        "threecnf_to_deletion",
        p,
        emitted.target,
        "3sat",
        target_id,
        encode,
        decode,
        target_id=target_id,
    )


def deletion_to_cnf(
    p, *, width_three=False, cardinality_encoding="auto", graph_encoding="auto"
):
    c, encode, decode = plan(
        p,
        CircuitCNF,
        width_three=width_three,
        cardinality_encoding=cardinality_encoding,
        graph_encoding=graph_encoding,
    )
    return _reduction(
        "deletion_to_cnf",
        p,
        c.finish(),
        p.kind,
        "3sat" if width_three else "sat",
        lambda w: c.evaluate(encode(w)),
        decode,
        width_three=width_three,
        cardinality_encoding=cardinality_encoding,
        graph_encoding=graph_encoding,
    )


def deletion_cnf_frontier(p, *, width_three=False):
    """Actual nondominated size vectors among the registered polynomial modes."""
    from np.encodings.cardinality import ENCODINGS

    variants = []
    for graph_encoding in ("cycles", "reachability"):
        for cardinality_encoding in ENCODINGS:
            r = deletion_to_cnf(
                p,
                width_three=width_three,
                graph_encoding=graph_encoding,
                cardinality_encoding=cardinality_encoding,
            )
            if not any(old.target == r.target for old in variants):
                variants.append(r)

    def costs(r):
        return tuple(r.target.parameters[key] for key in ("n", "m", "L", "k"))

    return tuple(
        r
        for r in variants
        if not any(
            costs(other) != costs(r)
            and all(a <= b for a, b in zip(costs(other), costs(r)))
            for other in variants
        )
    )
