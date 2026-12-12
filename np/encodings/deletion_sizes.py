"""Exact source-statistic parameter programs for deletion-family compilers."""

from np.classic import signed_bits

FUNCTIONS = ("cover_to_directed_deletion", "threecnf_to_deletion", "deletion_to_cnf")


def parameters(n, m, k, kind):
    directed = kind.startswith("directed-")
    arcs = kind == "directed-feedback-arc-set"
    return dict(
        n_v=n,
        **{"m_a" if directed else "m_e": m},
        directed=directed,
        loops=False,
        parallel_edges=False,
        vertex_id_bits=max(1, (n - 1).bit_length()),
        k=k,
        b_k=signed_bits((k,)),
        kind=kind,
        deleted_unit="arcs" if arcs else "vertices",
        threshold_semantics="at_most",
        minimal_only=False,
        slot_id_bits=max(1, ((m if arcs else n) - 1).bit_length()),
        graph_endpoint_payload_bits=2 * m * max(1, (n - 1).bit_length()),
        integer_payload_bits=signed_bits((k,)),
        witness_bits=m if arcs else n,
    )


def incoming_statistics(p):
    rows = {
        tuple(sorted(set(row)))
        for row in p.clauses
        if not any(-x in row for x in row)
    }
    u, b, t = (sum(len(row) == width for row in rows) for width in (1, 2, 3))
    used = {abs(lit) for row in rows for lit in row}
    return dict(
        n_s=p.nvars, u=u, b=b, t=t, z=int(() in rows), A=p.nvars - len(used),
        N=2 * p.nvars + u + 3 * b + 7 * t,
        M=p.nvars + u + 9 * b + 42 * t,
        K=p.nvars + 2 * b + 6 * t,
    )


def predict(entry, p):
    fn, options = entry["function"], entry.get("options", {})
    if fn == "cover_to_directed_deletion":
        return parameters(
            p.graph.nvertices, 2 * len(p.graph.edges), p.threshold, entry["target"]
        )
    if fn == "deletion_to_cnf":
        from .deletion_cnf import plan
        from .functional import ArithmeticCircuit

        c, _, _ = plan(p, ArithmeticCircuit, **options)
        return c.parameters
    if fn != "threecnf_to_deletion":
        raise ValueError(fn)
    stats = incoming_statistics(p)
    kind = entry["target"]
    if stats["z"]:
        return parameters(0, 0, -1, kind)
    n, m, k, a = (stats[key] for key in ("N", "M", "K", "A"))
    if kind == "directed-feedback-vertex-set":
        return parameters(n, 2 * m, k, kind)
    if kind == "directed-feedback-arc-set":
        if options.get("arc_division"):
            return parameters(2 * n, n + 2 * m, k, kind)
        return parameters(2 * n + 2 * a, n + 2 * m + 4 * a, k, kind)
    if options.get("fan_decision"):
        return parameters(n + m, 3 * m, k, kind)
    return parameters(n + m + a, 3 * m + 2 * a, k, kind)


DEFINITIONS = {
    "cover_to_directed_deletion": {
        "sizes": "n_v unchanged,m_a=2m_e,k unchanged; same full vertex-deletion/cover vector",
        "count": "every retained undirected edge becomes a directed two-cycle; an edgeless remainder is acyclic",
    },
    "threecnf_to_deletion": {
        "normalization": "Drop tautological clauses and duplicate clauses, deduplicate literals; retain all declared variables. u,b,t count normalized widths 1,2,3.",
        "contradiction": "Any normalized empty clause emits the zero-vertex target at bound -1.",
        "base": "N=2n+u+3b+7t, M=n+u+9b+42t, K=n+2b+6t. Every cover has size at least K by the local-tuple clique partition.",
        "unused": "A counts declared variables absent from every normalized clause. These are exactly the isolated variable-pair edges.",
        "DFVS": "n_v=N,m_a=2M,k=K",
        "FVS/OCT": "n_v=N+M+A,m_e=3M+2A,k=K",
        "FAS": "n_v=2N+2A,m_a=N+2M+4A,k=K",
        "witness": "Keep original cover bits, mapped to designated internal arcs for FAS. Tightness forbids any auxiliary deletion; no division.",
    },
    "deletion_to_cnf": {
        "constant_cases": "Negative k is fixed false. Zero slots is fixed true. k=0 has only the all-false source vector and emits its known truth value.",
        "views": "Bidirected DFVS, verified triangle fans and verified port/path graphs give cover clauses plus a global deletion bound. A clique-partition lower bound above k proves falsity; equality forces optional slots false. Checked functional table rows with scopes at most three are eliminated: n=number of Boolean pair classes, m=sum(2^scope_size-number_of_distinct_rows), L=sum(scope_size*(2^scope_size-number_of_distinct_rows)), k=max forbidden-row width. Otherwise tightness replaces the global bound by one negative clause per clique-partition block: raw n=N,m=M+q,L=2M+N; 3CNF adds S=sum max(block_size-3,0) variables,3S clauses,6S occurrences.",
        "graph": "Complete bounded-work simple-cycle enumeration gives minimal obstruction clauses. Every DFS edge examination is capped by max(64,4(n_v+m+1)^2); incomplete enumeration falls back to functional reachability. auto compares exact (L,n,m,k) costs of the complete-clause and reachability forms.",
        "reachability": "Directed: positive-length Warshall, forbid reachable diagonals. Forest: fixed-order edge insertion, forbid an already-connected retained edge. Bipartite: parity-double-graph connectivity, forbid v0 reaching v1.",
        "cardinality": "Full balanced binary sums, full prefix threshold definitions, or direct clauses guarded by binom(s,k+1)<=max(1,s^2). auto compares standalone gate-count recipes with a fixed false bit; the actual-output frontier additionally removes context-specific dominance. All internal gates are functionally defined.",
        "closed_counts": "I retained inputs; C fixed false bit (0/1); A binary AND, O binary OR, X XOR recipe gates after folding/sharing; CM remaining user clauses, CL their raw occurrences; S unique OR prefix splits. n=I+C+A+O+X+S; m=C+3(A+O)+4X+CM+3S; L=C+7(A+O)+12X+CL+6S. Every source statistic is evaluated by the polynomial recipe before any witness counting.",
        "accounting": "Constant folding, gate sharing and clause splitting are counted by an arithmetic backend without emitting target clauses. Full output n,m,L,k,k_bound,ID widths,witness width are checked against actual CNF.",
    },
}


def environment(entry, p):
    if entry["function"] == "cover_to_directed_deletion":
        return dict(
            V_s=p.graph.nvertices,
            E_s=len(p.graph.edges),
            K_s=p.threshold,
            B_s=signed_bits((p.threshold,)),
        )
    if entry["function"] == "threecnf_to_deletion":
        return incoming_statistics(p)
    from .deletion_cnf import plan
    from .functional import ArithmeticCircuit

    c, _, _ = plan(p, ArithmeticCircuit, **entry.get("options", {}))
    q = c.parameters
    C = int(c.false is not None)
    A = c.ops["and"]
    O = c.ops["or"]
    X = c.ops["xor"]
    S = c.ops["split_or"]
    CM = q["m"] - C - 3 * (A + O) - 4 * X - 3 * S
    CL = q["L"] - C - 7 * (A + O) - 12 * X - 6 * S
    return {
        **{"OUT_" + key: value for key, value in q.items()},
        "I": c.inputs,
        "C": C,
        "A": A,
        "O": O,
        "X": X,
        "S": S,
        "CM": CM,
        "CL": CL,
    }


def spec(entry):
    options = entry.get("options", {})
    arc_division = options.get("arc_division", False)
    fan_decision = options.get("fan_decision", False)
    keys = (
        ("n", "m", "L", "k", "k_bound", "variable_id_bits", "witness_bits")
        if entry["target"] in ("sat", "3sat")
        else tuple(parameters(0, 0, 0, entry["target"]))
    )
    destination = {k: "OUT_" + k for k in keys}
    cases = None
    if entry["function"] != "deletion_to_cnf":
        kind = entry["target"]

        def vector(nv, ne, kk, bits):
            directed = kind.startswith("directed-")
            slots = ne if kind == "directed-feedback-arc-set" else nv
            vb = "max(1,bit_length((" + nv + ")-1))"
            return dict(
                n_v=nv,
                **{"m_a" if directed else "m_e": ne},
                directed=str(directed),
                loops="False",
                parallel_edges="False",
                vertex_id_bits=vb,
                k=kk,
                b_k=bits,
                kind=repr(kind),
                deleted_unit=repr(
                    "arcs" if kind == "directed-feedback-arc-set" else "vertices"
                ),
                threshold_semantics=repr("at_most"),
                minimal_only="False",
                slot_id_bits="max(1,bit_length((" + slots + ")-1))",
                graph_endpoint_payload_bits="2*(" + ne + ")*(" + vb + ")",
                integer_payload_bits=bits,
                witness_bits=slots,
            )

        if entry["function"] == "cover_to_directed_deletion":
            destination = vector("V_s", "2*E_s", "K_s", "B_s")
        else:
            if kind == "directed-feedback-vertex-set":
                nv, ne = "N", "2*M"
            elif kind == "directed-feedback-arc-set":
                nv, ne = ("2*N", "N+2*M") if arc_division else ("2*N+2*A", "N+2*M+4*A")
            else:
                nv, ne = ("N+M", "3*M") if fan_decision else ("N+M+A", "3*M+2*A")
            cases = [
                dict(condition="z>0", destination=vector("0", "0", "-1", "1")),
                dict(
                    condition="z=0", destination=vector(nv, ne, "K", "1+bit_length(K)")
                ),
            ]
    if entry["function"] == "deletion_to_cnf":
        total = "I+C+A+O+X+S"
        destination.update(
            n=total,
            m="C+3*(A+O)+4*X+CM+3*S",
            L="C+7*(A+O)+12*X+CL+6*S",
            variable_id_bits="max(1,bit_length(" + total + "))",
            witness_bits=total,
        )
    definitions = DEFINITIONS[entry["function"]]
    if arc_division:
        definitions = dict(
            definitions,
            FAS="n_v=2N,m_a=N+2M,k=K",
            witness="Each isolated variable pair contributes one independent binary cut tag.",
        )
    if fan_decision:
        definitions = dict(
            definitions,
            **{"FVS/OCT": "n_v=N+M,m_e=3M,k=K"},
            witness="Repair an uncovered base edge by selecting its first endpoint. This is a left inverse of the ordinary core extension.",
            total_count="For z=0, #target * 2**A = #source * 3**A. The empty-clause branch has both counts zero.",
        )
    return dict(
        id=entry["id"],
        source=entry["source"],
        target=entry["target"],
        counting=entry.get("counting", "bijective"),
        definitions=definitions,
        cases=cases
        or [
            dict(
                condition="all valid source instances",
                destination=destination,
            )
        ],
        fiber_per_source_witness=("nonuniform in general" if fan_decision else
                                  "1 if z>0 else 2**A" if arc_division else "1"),
        optimality_status="exact_scenario_maps_not_global_literature_optimality",
        predictor="np.encodings.deletion_sizes.predict",
        evidence="GRAPH_DELETION.md; tests/test_deletion_native.py; tests/test_deletion_encodings.py",
    )
