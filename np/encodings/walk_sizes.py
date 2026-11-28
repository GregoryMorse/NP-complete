"""Exact graph and padded-position size vectors from source statistics."""

from np.classic import signed_bits
from .walk_cnf import plan
from .recipe_sizes import Recipe, environment as circuit_environment, destination

FUNCTIONS = ("hamiltonian_to_longest_walk", "longest_walk_to_cnf")


def walk_vector(n, m, k, cyclic):
    b = max(1, (n - 1).bit_length())
    l = max(1, n.bit_length())
    return dict(
        n_v=n,
        m_e=m,
        k=k,
        b_k=signed_bits((k,)),
        directed=False,
        loops=False,
        parallel_edges=False,
        vertex_id_bits=b,
        graph_endpoint_payload_bits=2 * m * b,
        integer_payload_bits=signed_bits((k,)),
        kind="longest-cycle" if cyclic else "longest-path",
        threshold_semantics="at_least",
        length_unit="vertices",
        minimum_vertices=max(3 if cyclic else 1, k),
        empty_witness=False,
        rotation="quotiented" if cyclic else "not_applicable",
        reversal="quotiented",
        witness="variable_length_vertex_tuple",
        witness_length_bits=l,
        witness_bits=n * b + l,
    )


def environment(entry, p):
    if entry["function"] == "longest_walk_to_cnf":
        c, _, _ = plan(p, Recipe, **entry.get("options", {}))
        return circuit_environment(c)
    cyclic = entry.get("options", {}).get("cyclic", False)
    g = p if cyclic else p.graph
    n = g.nvertices if cyclic or g.nvertices else 1
    return dict(N=n, M=len(g.edges), K=n)


def predict(entry, p):
    env = environment(entry, p)
    if entry["function"] == "longest_walk_to_cnf":
        return {k[4:]: v for k, v in env.items() if k.startswith("OUT_")}
    return walk_vector(
        env["N"], env["M"], env["K"], entry.get("options", {}).get("cyclic", False)
    )


def spec(entry):
    if entry["function"] == "longest_walk_to_cnf":
        dest = destination()
    else:
        cyclic = entry.get("options", {}).get("cyclic", False)
        b = "max(1,bit_length(N-1))"
        l = "max(1,bit_length(N))"
        dest = dict(
            n_v="N",
            m_e="M",
            k="K",
            b_k="1+bit_length(K)",
            directed="False",
            loops="False",
            parallel_edges="False",
            vertex_id_bits=b,
            graph_endpoint_payload_bits="2*M*(" + b + ")",
            integer_payload_bits="1+bit_length(K)",
            kind=repr("longest-cycle" if cyclic else "longest-path"),
            threshold_semantics="'at_least'",
            length_unit="'vertices'",
            minimum_vertices="max(" + str(3 if cyclic else 1) + ",K)",
            empty_witness="False",
            rotation=repr("quotiented" if cyclic else "not_applicable"),
            reversal="'quotiented'",
            witness="'variable_length_vertex_tuple'",
            witness_length_bits=l,
            witness_bits="N*(" + b + ")+(" + l + ")",
        )
    return dict(
        id=entry["id"],
        source=entry["source"],
        target=entry["target"],
        counting="bijective",
        definitions=dict(
            spanning="N=n,M=m,K=n, with empty Hamiltonian path mapped to the singleton path N=1,M=0,K=1. Undirected cycles retain their minimum-three-vertex convention.",
            padding="l=max(k,1) for paths or max(k,3) for cycles. If l>n or every component is too small emit false; forests have no cycles. A singleton path emits true. An edgeless path domain emits a binary vertex index with ceil(log2(n)) inputs and direct upper-bound clauses. Otherwise n rows, first l with n real labels, remaining n-l with n+1 labels including a unique suffix sentinel. I=n*n+n-l.",
            direct_counts="D=l*binom(n,2)+(n-l)*binom(n+1,2), Q=max(n-l-1,0), R=n*binom(n,2), H=n*(n-1)-2m. Row clauses: n+D, occurrences I+2D; suffix clauses Q,2Q; distinct R,2R; consecutive adjacency (n-1)*H,2(n-1)*H. Terminal reversal t=n-max(1,l-1) for paths and t=n-l+1 for cycles: t*binom(n,2) clauses,(3t-1)*binom(n,2) occurrences. Cycles add (n-1)*binom(n,2) minimum-root clauses of width two, plus t*H closure clauses with (3t-1)*H occurrences. n>=2 in these formulas.",
            compact="Every prefix OR is fully defined; compact exact-one forms and width-three splitting use the shared gate recipe n=I+B+A+G+X+5F+C+S,m=B+J+G+3A+4X+17F+3C+Z+U+3S,L=B+3J+G+7A+12X+45F+7C+2Z+V+6S.",
        ),
        cases=[dict(condition="all valid source instances", destination=dest)],
        fiber_per_source_witness="1",
        optimality_status="exact_direct_baselines_global_literature_optimum_unproved",
        predictor="np.encodings.walk_sizes.predict",
        evidence="LONG_WALKS.md; tests/test_walks.py",
    )
