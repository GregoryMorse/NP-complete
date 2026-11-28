"""Direct spanning-bound inclusions and exact padded-position verifiers."""

from np.classic import _reduction
from np.graphs import Graph
from np.circuits import CircuitCNF
from np.families.walks import LongestWalk
from np.encodings.walk_cnf import plan


def hamiltonian_to_longest_walk(p, *, cyclic=False):
    graph = p if cyclic else p.graph
    if graph.directed:
        raise ValueError("undirected Hamiltonian source required")
    if not cyclic and not graph.nvertices:
        out = LongestWalk(Graph(1, (), False), 1)
        encode = lambda w: (0,)
        decode = lambda w: ()
    else:
        out = LongestWalk(
            graph, graph.nvertices, "longest-cycle" if cyclic else "longest-path"
        )
        encode = decode = tuple
    return _reduction(
        "hamiltonian_to_longest_walk",
        p,
        out,
        "undirected-hamiltonian-cycle" if cyclic else "undirected-hamiltonian-path",
        out.kind,
        encode,
        decode,
        cyclic=cyclic,
    )


def longest_walk_to_cnf(p, *, width_three=False, domain_encoding="direct"):
    c, encode, decode = plan(
        p, CircuitCNF, width_three=width_three, domain_encoding=domain_encoding
    )
    return _reduction(
        "longest_walk_to_cnf",
        p,
        c.finish(),
        p.kind,
        "3sat" if width_three else "sat",
        lambda w: c.evaluate(encode(w)),
        decode,
        width_three=width_three,
        domain_encoding=domain_encoding,
    )


def longest_walk_cnf_frontier(p, *, width_three=False):
    candidates = []
    for mode in ("direct", "compact"):
        r = longest_walk_to_cnf(p, width_three=width_three, domain_encoding=mode)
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
