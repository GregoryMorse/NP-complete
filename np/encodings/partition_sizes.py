"""Full source-statistic size maps for canonical clique partitions."""

from np.classic import signed_bits
from .normalization import normalized_clauses
from .recipe_sizes import Recipe, environment as circuit_environment, destination
from .partition_cnf import plan

FUNCTIONS = (
    "sat_to_clique_partition",
    "normalized_coloring_to_partition",
    "clique_partition_to_coloring",
    "clique_partition_to_cnf",
)


def partition_vector(n, m, k):
    b = max(1, (min(n, max(0, k)) - 1).bit_length())
    v = max(1, (n - 1).bit_length())
    return dict(
        n_v=n,
        m_e=m,
        k=k,
        b_k=signed_bits((k,)),
        directed=False,
        loops=False,
        parallel_edges=False,
        vertex_id_bits=v,
        block_id_bits=b,
        graph_endpoint_payload_bits=2 * m * v,
        integer_payload_bits=signed_bits((k,)),
        kind="vertex-clique-partition",
        threshold_semantics="at_most",
        blocks="unordered_nonempty",
        witness="restricted_growth_vertex_labels",
        witness_bits=n * b,
    )


def palette_statistics(p):
    rows = normalized_clauses(p)
    if any(not row for row in rows):
        return 4, 6
    a = len({-x for row in rows for x in row if x < 0})
    g = sum(max(len(row) - 1, 0) for row in rows)
    u = len({row[0] for row in rows if len(row) == 1})
    h = sum(len(row) >= 2 for row in rows)
    return 3 + p.nvars + a + 4 * g, 3 + p.nvars + 2 * a + 10 * g + u + h


def environment(entry, p):
    fn = entry["function"]
    if fn == "clique_partition_to_cnf":
        c, _, _ = plan(p, Recipe, **entry.get("options", {}))
        return circuit_environment(c)
    if fn == "sat_to_clique_partition":
        rows = normalized_clauses(p)
        if () in rows:
            return dict(N=0, M=0, K=-1, BK=1)
        if not rows and (
            not p.nvars
            or entry.get("options", {}).get("free_encoding", "palette") == "matching"
        ):
            k = 2 * p.nvars
            return dict(N=k, M=p.nvars, K=k, BK=signed_bits((k,)))
        n, m = palette_statistics(p)
        return dict(N=n, M=n * (n - 1) // 2 - m, K=3, BK=3)
    if fn == "normalized_coloring_to_partition":
        n = p.graph.nvertices
        k = min(n, p.colors)
        return dict(
            N=n, M=n * (n - 1) // 2 - len(p.graph.edges), K=k, BK=signed_bits((k,))
        )
    if fn == "clique_partition_to_coloring":
        n = p.graph.nvertices if p.threshold >= 0 else 1
        m = n * (n - 1) // 2 - len(p.graph.edges) if p.threshold >= 0 else 0
        k = min(n, p.threshold) if p.threshold >= 0 else 0
        return dict(N=n, M=m, K=k)
    raise ValueError(fn)


def predict(entry, p):
    env = environment(entry, p)
    if entry["function"] == "clique_partition_to_cnf":
        return {k[4:]: v for k, v in env.items() if k.startswith("OUT_")}
    n, m, k = (env[x] for x in ("N", "M", "K"))
    if entry["function"] != "clique_partition_to_coloring":
        return partition_vector(n, m, k)
    b = max(1, (min(n, k) - 1).bit_length())
    return dict(
        n_v=n,
        m_e=m,
        k=k,
        b_k=max(1, k.bit_length()),
        color_bits=b,
        witness_bits=n * b,
        precolored=0,
        kind="normalized-graph-coloring",
        color_permutations="quotiented",
    )


def spec(entry):
    fn = entry["function"]
    if fn == "clique_partition_to_cnf":
        dest = destination()
    elif fn == "clique_partition_to_coloring":
        b = "max(1,bit_length(min(N,max(0,K))-1))"
        dest = dict(
            n_v="N",
            m_e="M",
            k="K",
            b_k="max(1,bit_length(K))",
            color_bits=b,
            witness_bits="N*(" + b + ")",
            precolored="0",
            kind="'normalized-graph-coloring'",
            color_permutations="'quotiented'",
        )
    else:
        b = "max(1,bit_length(min(N,max(0,K))-1))"
        v = "max(1,bit_length(N-1))"
        dest = dict(
            n_v="N",
            m_e="M",
            k="K",
            b_k="BK",
            directed="False",
            loops="False",
            parallel_edges="False",
            vertex_id_bits=v,
            block_id_bits=b,
            graph_endpoint_payload_bits="2*M*(" + v + ")",
            integer_payload_bits="BK",
            kind="'vertex-clique-partition'",
            threshold_semantics="'at_most'",
            blocks="'unordered_nonempty'",
            witness="'restricted_growth_vertex_labels'",
            witness_bits="N*(" + b + ")",
        )
    return dict(
        id=entry["id"],
        source=entry["source"],
        target=entry["target"],
        counting="bijective",
        definitions=dict(
            palette="Drop tautologies, duplicate clauses and repeated literals, retaining all declared variables. An empty clause emits N=0,M=0,K=-1,BK=1. Zero declared variables and no clauses emit the empty true target. In matching mode a free n-variable formula emits N=2n,M=n,K=2n,BK=1+bit_length(K); each edge independently merges or splits. Otherwise use the palette graph. Otherwise a=#distinct negated variables, g=sum(max(width-1,0)), u=#distinct signed units,h=#clauses of width>=2; N=3+n+a+4g,E=3+n+2a+10g+u+h. Output M=binom(N,2)-E,K=3,BK=3.",
            complement="N=source order,M=binom(N,2)-source edges,K=min(N,source palette/bound). Negative partition bound emits one vertex with zero colors.",
            onehot="d_i=min(i+1,K),I=sum d_i,D=sum binom(d_i,2),P=sum_{i,a=1..d_i-1}(i-a+2),F0=sum_{i<j nonedge}d_i. Raw direct counts n=I,m=I+D+F0,L=I+2D+P+2F0. Constant cases and compact/3CNF forms are evaluated by the independent recipe.",
            gates="I inputs,B fixed false bit,A AND,G OR,J total OR fan-in,X XOR,F full-adder bits,C comparison AND,Z comparison checks,S OR splits,U/V remaining user clause count/occurrences. n=I+B+A+G+X+5F+C+S; m=B+J+G+3A+4X+17F+3C+Z+U+3S; L=B+3J+G+7A+12X+45F+7C+2Z+V+6S.",
        ),
        cases=[dict(condition="all valid source instances", destination=dest)],
        fiber_per_source_witness="1",
        optimality_status="exact_scenario_forms_global_literature_optimum_unproved",
        predictor="np.encodings.partition_sizes.predict",
        evidence="CLIQUE_PARTITIONS.md; tests/test_partitions.py",
    )
