"""Raw witness bijections into graph deletion, and functional outgoing CNF."""

from np.classic import _reduction
from np.graphs import Graph
from np.circuits import CircuitCNF
from np.families.deletions import GraphDeletion, KINDS
from np.encodings.local_tuples import build as tuple_layout
from np.encodings.deletion_layout import (
    from_local_tuple_layout,
    from_local_tuples_with_arc_division,
    repair_cover,
)
from np.encodings.deletion_cnf import plan
from np.reductions import Reduction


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


def threecnf_to_deletion(p, *, target_id="feedback-vertex-set", arc_division=False, fan_decision=False):
    if target_id not in KINDS:
        raise ValueError("unknown deletion target")
    if arc_division and target_id != "directed-feedback-arc-set":
        raise ValueError("arc division requires a directed feedback arc set target")
    if fan_decision and target_id not in ("feedback-vertex-set", "odd-cycle-transversal"):
        raise ValueError("one-copy fan requires an undirected deletion target")
    layout = tuple_layout(p)
    if arc_division:
        return _arc_division(p, layout)
    if fan_decision:
        return _fan_decision(p, layout, target_id)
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


def _fan_decision(p, layout, target_id):
    from np.formulas import predict_parameters

    emitted = from_local_tuple_layout(layout, target_id, double_isolated=False)
    target = emitted.target
    entry = dict(
        id="threecnf_to_deletion", source="3sat", target=target_id,
        function="threecnf_to_deletion", options=dict(target_id=target_id, fan_decision=True),
        counting="decision_only",
    )
    if target.parameters != predict_parameters(entry, p):
        raise AssertionError("one-copy fan size map failed")

    def encode(w):
        if not p.accepts(w):
            raise ValueError("invalid source witness")
        result = emitted.extend(tuple(not b for b in layout.encode(w)))
        if not target.accepts(result):
            raise AssertionError("invalid one-copy fan witness")
        return result

    def decode(w):
        if not target.accepts(w):
            raise ValueError("invalid target witness")
        cover = repair_cover(layout.graph, emitted.restrict(w))
        result = layout.decode(tuple(not b for b in cover))
        if not p.accepts(result):
            raise AssertionError("invalid repaired assignment")
        return result

    return Reduction(
        entry["id"], entry["source"], entry["target"], p, target,
        entry["counting"], target.size, decode, encode, dict(classic_entry=entry),
    )


def _arc_division(p, layout):
    from np.formulas import predict_parameters

    tagged = from_local_tuples_with_arc_division(layout)
    target = tagged.layout.target
    entry = dict(
        id="threecnf_to_deletion",
        source="3sat",
        target=target.kind,
        function="threecnf_to_deletion",
        options=dict(target_id=target.kind, arc_division=True),
        counting="constant_factor",
        count_factor_kind="arc_deletion_unused_variables",
        count_factor_formula="1 if z>0 else 2**A",
    )
    if target.parameters != predict_parameters(entry, p):
        raise AssertionError("compact arc deletion size map failed")

    def encode(w, tag=0):
        if not p.accepts(w):
            raise ValueError("invalid source witness")
        result = tagged.encode(tuple(not b for b in layout.encode(w)), tag)
        if not target.accepts(result):
            raise AssertionError("invalid tagged arc deletion witness")
        return result

    def decode(w):
        if not target.accepts(w):
            raise ValueError("invalid target witness")
        cover, tag = tagged.decode(w)
        result = layout.decode(tuple(not b for b in cover))
        if not p.accepts(result):
            raise AssertionError("invalid decoded assignment")
        return result, tag

    return Reduction(
        entry["id"], entry["source"], entry["target"], p, target,
        entry["counting"], target.size, lambda w: decode(w)[0], encode,
        dict(classic_entry=entry, count_factor=tagged.factor,
             fiber_law="one independent binary cut tag per unused declared variable"),
        encode_tagged=encode, decode_tagged=decode,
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
