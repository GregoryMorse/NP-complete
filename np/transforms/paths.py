"""Direct paths constructions with explicit witness contracts."""

from np.classic import _reduction
from np.graphs import Graph, canonical_cycle
from np.rubin import HamiltonianPath
from np.families.models import STPath
from np.reductions import Reduction


def cycle_to_st_path(p):
    n = p.nvertices
    if not p.directed:
        raise ValueError("directed HC required")
    if n < 2:
        out = STPath(Graph(2, ()), 0, 1)
    else:
        out = STPath(
            Graph(n + 1, tuple((a, n if b == 0 else b) for a, b in p.edges)), 0, n
        )
    return _reduction(
        "cycle_to_st_path",
        p,
        out,
        "directed-hamiltonian-cycle",
        "st-directed-hamiltonian-path",
        lambda w: w + (n,),
        lambda w: w[:-1],
    )


def st_path_to_cycle(p):
    g = p.graph
    n = g.nvertices
    start, finish = p.start, p.end
    if n > 1 and start == finish:
        out = Graph(0, ())
    else:
        # A spanning path with an internal vertex cannot go straight to its finish.
        kept = tuple(
            (u, v) for u, v in g.edges
            if u != finish and v != start and (n <= 2 or (u, v) != (start, finish))
        )
        out = Graph(n + 1, kept + ((finish, n), (n, start)))

    def decode(w):
        j = w.index(n)
        return w[j + 1 :] + w[:j]

    return _reduction(
        "st_path_to_cycle",
        p,
        out,
        "st-directed-hamiltonian-path",
        "directed-hamiltonian-cycle",
        lambda w: canonical_cycle(w + (n,)),
        decode,
    )


def cycle_to_directed_path(p):
    n = p.nvertices
    if not p.directed:
        raise ValueError("directed HC required")
    out = (
        HamiltonianPath(Graph(2, ()))
        if n < 2
        else HamiltonianPath(
            Graph(n + 1, tuple((a, n if b == 0 else b) for a, b in p.edges))
        )
    )
    return _reduction(
        "cycle_to_directed_path",
        p,
        out,
        "directed-hamiltonian-cycle",
        "directed-hamiltonian-path",
        lambda w: w + (n,),
        lambda w: w[:-1],
    )


def directed_cycle_to_undirected_path(p):
    """Split vertices into triples, cut the root seam, and pin the in-port."""
    n = p.nvertices
    if not p.directed:
        raise ValueError("directed HC required")
    if n < 2:
        out = HamiltonianPath(Graph(2, (), False))
    else:
        edges = [
            edge
            for v in range(n)
            for edge in ((3 * v, 3 * v + 1), (3 * v + 1, 3 * v + 2))
            if edge != (0, 1)
        ]
        edges.extend((3 * a + 2, 3 * b) for a, b in p.edges)
        # Port 1 already has degree one after the seam is cut.
        edges.append((0, 3 * n))
        out = HamiltonianPath(Graph(3 * n + 1, tuple(edges), False))

    def encode(w):
        expanded = tuple(node for v in w for node in (3 * v, 3 * v + 1, 3 * v + 2))
        return expanded[1:] + (0, 3 * n)

    def decode(w):
        expanded = (0,) + w[:-2]
        return tuple(expanded[j] // 3 for j in range(0, len(expanded), 3))

    return _reduction(
        "directed_cycle_to_undirected_path",
        p,
        out,
        "directed-hamiltonian-cycle",
        "undirected-hamiltonian-path",
        encode,
        decode,
    )


def undirected_to_directed_counted(p):
    """Two oriented witnesses per unoriented tour; compact dense-case option."""
    if p.directed:
        raise ValueError("undirected source required")
    out = (
        Graph(0, ())
        if p.nvertices < 3
        else Graph(
            p.nvertices, tuple(arc for a, b in p.edges for arc in ((a, b), (b, a)))
        )
    )

    def encode(w):
        if not p.accepts(w):
            raise ValueError("invalid source cycle")
        return tuple(w)

    def decode(w):
        if not out.accepts(w):
            raise ValueError("invalid target cycle")
        return canonical_cycle(w, directed=False)

    entry = dict(
        id="H04F",
        source="undirected-hamiltonian-cycle",
        target="directed-hamiltonian-cycle",
        function="undirected_to_directed_counted",
        counting="constant_factor",
    )
    return Reduction(
        "H04F",
        entry["source"],
        entry["target"],
        p,
        out,
        "constant_factor",
        out.size,
        decode,
        encode,
        dict(
            classic_entry=entry,
            count_factor=2,
            fiber_law="two traversal orientations per canonical undirected tour",
        ),
    )


def undirected_cycle_options(p):
    """Keep the exact map; expose factor two only where its size improves.

    Low-level registered constructors remain available for audits. This is the
    scenario frontier for the H07/H04F pair, not a global literature frontier.
    """
    from np.hamiltonian import undirected_to_directed_bijective

    exact = undirected_to_directed_bijective(p)
    degree = min(map(len, p.adjacency), default=0)
    return (exact, undirected_to_directed_counted(p)) if degree >= 4 else (exact,)
