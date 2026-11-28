"""Physical complement and palette constructions with canonical block maps."""

from np.classic import _reduction
from np.encodings.normalization import normalized_clauses
from np.model import CNF
from np.graphs import Graph
from np.families.partitions import CliquePartition, complement
from np.families.coloring import Coloring
from np.circuits import CircuitCNF
from np.encodings.partition_cnf import plan


def sat_to_clique_partition(p, *, source_id="sat", free_encoding="palette"):
    from .coloring import palette_construction

    if free_encoding not in ("palette", "matching"):
        raise ValueError("unknown free-variable construction")
    clauses = normalized_clauses(p)
    if () in clauses:
        out = CliquePartition(Graph(0, (), False), -1)
        encode = decode = lambda w: ()
    elif not clauses and (not p.nvars or free_encoding == "matching"):
        out = CliquePartition(
            Graph(
                2 * p.nvars, tuple((2 * i, 2 * i + 1) for i in range(p.nvars)), False
            ),
            2 * p.nvars,
        )

        def encode(w):
            result = []
            label = 0
            for bit in w:
                result.extend((label, label + int(bit)))
                label += 1 + int(bit)
            return tuple(result)

        decode = lambda w: tuple(w[2 * i] != w[2 * i + 1] for i in range(p.nvars))
    else:
        graph, encode, decode = palette_construction(CNF(p.nvars, clauses))
        out = CliquePartition(complement(graph), 3)
    return _reduction(
        "sat_to_clique_partition",
        p,
        out,
        source_id,
        out.kind,
        encode,
        decode,
        source_id=source_id,
        free_encoding=free_encoding,
    )


def normalized_coloring_to_partition(p, *, source_id="normalized-graph-coloring"):
    if p.kind != source_id or not source_id.startswith("normalized-"):
        raise ValueError("normalized coloring relation required")
    out = CliquePartition(complement(p.graph), min(p.graph.nvertices, p.colors))
    return _reduction(
        "normalized_coloring_to_partition",
        p,
        out,
        source_id,
        out.kind,
        tuple,
        tuple,
        source_id=source_id,
    )


def clique_partition_to_coloring(p):
    if p.threshold < 0:
        out = Coloring(Graph(1, (), False), 0, kind="normalized-graph-coloring")
        encode = decode = lambda w: ()
    else:
        out = Coloring(
            complement(p.graph),
            min(p.graph.nvertices, p.threshold),
            kind="normalized-graph-coloring",
        )
        encode = decode = tuple
    return _reduction(
        "clique_partition_to_coloring", p, out, p.kind, out.kind, encode, decode
    )


def clique_partition_to_cnf(p, *, width_three=False, domain_encoding="direct"):
    c, encode, decode = plan(
        p, CircuitCNF, width_three=width_three, domain_encoding=domain_encoding
    )
    return _reduction(
        "clique_partition_to_cnf",
        p,
        c.finish(),
        p.kind,
        "3sat" if width_three else "sat",
        lambda w: c.evaluate(encode(w)),
        decode,
        width_three=width_three,
        domain_encoding=domain_encoding,
    )


def clique_partition_cnf_frontier(p, *, width_three=False):
    from np.encodings.partition_cnf import ENCODINGS

    candidates = []
    for mode in ENCODINGS:
        r = clique_partition_to_cnf(p, width_three=width_three, domain_encoding=mode)
        if not any(r.target == old.target for old in candidates):
            candidates.append(r)
    costs = lambda r: tuple(r.target.parameters[k] for k in ("n", "m", "L", "k"))
    return tuple(
        r
        for r in candidates
        if not any(
            costs(t) != costs(r) and all(a <= b for a, b in zip(costs(t), costs(r)))
            for t in candidates
        )
    )
