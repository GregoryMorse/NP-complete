"""Exact arithmetic graph-map, list and palette parameter maps."""

from itertools import combinations
from math import prod
from .constraint_sizes import _csp_summary
from .graph_anchors import anchor_regions

FUNCTIONS = (
    "sat_to_precoloring",
    "precoloring_to_lists",
    "lists_to_precoloring",
    "lists_to_csp",
    "csp_to_typed_map",
    "csp_to_compact_map",
    "graph_map_to_csp",
    "graph_map_to_cnf",
)


def mapping_parameters(n, m, h, e, directed, kind):
    return dict(
        n_G=n,
        m_G=m,
        n_H=h,
        m_H=e,
        directed=directed,
        loops=False,
        pattern_id_bits=max(1, (n - 1).bit_length()),
        host_id_bits=max(1, (h - 1).bit_length()),
        witness_bits=n * max(1, (h - 1).bit_length()),
        injective=kind != "graph-homomorphism",
        induced=kind == "induced-subgraph-isomorphism",
        count_images=False,
        kind=kind,
    )


def list_parameters(n, m, entries, empty):
    return dict(
        n_v=n,
        m_e=m,
        k=3,
        list_entries=entries,
        empty_lists=empty,
        list_payload_bits=2 * entries,
        vertex_id_bits=max(1, (n - 1).bit_length()),
        witness_bits=2 * n,
        kind="list-3-coloring",
        labeled_colors=True,
    )


def predict(entry, p):
    fn = entry["function"]
    if fn == "graph_map_to_cnf":
        from .graph_map_cnf import plan
        from .functional import ArithmeticCircuit

        c, _, _ = plan(p, ArithmeticCircuit, **entry.get("options", {}))
        return c.parameters
    if fn == "sat_to_precoloring":
        from .size_maps import predict as color_predict

        options = dict(
            source_id=entry.get("options", {}).get("source_id", "sat"),
            target_id="anchored-3-coloring",
        )
        output = color_predict(
            dict(
                function="sat_to_coloring",
                options=options,
                target="anchored-3-coloring",
            ),
            p,
        )
        removed = 0
        if not any(not row for row in p.clauses):
            gates = sum(max(len(row) - 1, 0) for row in p.clauses)
            removed = 3 - int(bool(p.clauses)) - int(gates > 0) - int(p.nvars > 0)
        return {
            **output,
            "n_v": output["n_v"] - removed,
            "m_e": output["m_e"] - 3,
            "witness_bits": 2 * (output["n_v"] - removed),
            "precolored": 3 - removed,
            "kind": "precoloring-extension-3",
        }
    if fn == "precoloring_to_lists":
        n = p.graph.nvertices
        return list_parameters(n, len(p.graph.edges), 3 * n - 2 * len(p.fixed), 0)
    if fn == "lists_to_precoloring":
        if any(not row for row in p.lists):
            n, m, f = 2, 1, 2
        else:
            original = p.graph.nvertices
            singleton = [(v, row[0]) for v, row in enumerate(p.lists) if len(row) == 1]
            available = {
                c: min(v for v, color in singleton if color == c) for _, c in singleton
            }
            required = sorted(
                {
                    c
                    for row in p.lists
                    if len(row) == 2
                    for c in range(3)
                    if c not in row
                }
            )
            fresh = [c for c in required if c not in available]
            references = available | {c: original + j for j, c in enumerate(fresh)}
            added = {
                tuple(sorted((v, references[c])))
                for v, row in enumerate(p.lists)
                if len(row) == 2
                for c in range(3)
                if c not in row
            }
            n = original + len(fresh)
            m = len(set(p.graph.edges) | added)
            f = len(singleton) + len(fresh)
        return dict(
            n_v=n,
            m_e=m,
            k=3,
            b_k=2,
            color_bits=2,
            witness_bits=2 * n,
            precolored=f,
            kind="precoloring-extension-3",
            color_permutations="retained",
        )
    if fn == "lists_to_csp":
        if hasattr(p, "lists"):
            domains = p.lists
        else:
            fixed = dict(p.fixed)
            domains = tuple(
                (fixed[v],) if v in fixed else (0, 1, 2)
                for v in range(p.graph.nvertices)
            )
        shapes = tuple(
            (
                (a, b),
                len(domains[a]) * len(domains[b])
                - len(set(domains[a]) & set(domains[b])),
            )
            for a, b in p.graph.edges
        )
        return _csp_summary(domains, shapes, "binary-csp")
    if fn in ("csp_to_typed_map", "csp_to_compact_map"):
        if any(not d for d in p.domains) or any(not rows for _, rows in p.tables):
            return mapping_parameters(
                1, 0, 0, 0, fn == "csp_to_typed_map", entry["target"]
            )
        active = tuple(
            (scope, rows)
            for scope, rows in p.tables
            if len(rows) != prod(len(p.domains[v]) for v in scope)
        )
        n, c = len(p.domains), len(active)
        s = n + c
        sizes = tuple(map(len, p.domains)) + tuple(len(rows) for _, rows in active)
        total = sum(sizes)
        if fn == "csp_to_typed_map" and s <= 1:
            return mapping_parameters(s, 0, total, 0, True, entry["target"])
        if fn == "csp_to_compact_map":
            cross = (total * total - sum(d * d for d in sizes)) // 2
            forbidden = sum(
                len(rows) * sum(len(p.domains[v]) - 1 for v in scope)
                for scope, rows in active
            )
            return mapping_parameters(
                s, s * (s - 1) // 2, total, cross - forbidden, False, entry["target"]
            )
        anchors, _ = anchor_regions(n, c)
        spine = anchors - 1
        incidences = sum(len(scope) for scope, _ in active)
        links = sum(len(scope) * len(rows) for scope, rows in active)
        return mapping_parameters(
            anchors + s,
            spine + 2 * s + incidences,
            anchors + total,
            spine + 2 * total + links,
            True,
            entry["target"],
        )
    if fn == "graph_map_to_csp":
        n, h = p.pattern.nvertices, p.host.nvertices
        a, b = p.pattern.adjacency, p.host.adjacency
        shapes = []
        for i, j in combinations(range(n), 2):
            forward, reverse = j in a[i], i in a[j]
            if not p.injective and not forward and not reverse:
                continue
            q = sum(
                (not p.injective or x != y)
                and (forward == (y in b[x]) if p.induced else not forward or y in b[x])
                and (reverse == (x in b[y]) if p.induced else not reverse or x in b[y])
                for x in range(h)
                for y in range(h)
            )
            shapes.append(((i, j), q))
        return _csp_summary((tuple(range(h)),) * n, shapes, "binary-csp")
    raise ValueError(fn)


DEFINITIONS = {
    "graph_map_to_cnf": {
        "constant_cases": "Empty pattern: true with zero variables; empty host or injective n>h or an impossible pair: false with zero variables; h=1 has one known map or none.",
        "domain_direct": "n groups of h one-hot bits: each group M=1+binom(h,2),L=h^2. For width-three h>=4 uses the smaller terminal-three form below, also when direct was requested.",
        "domain_counter": "Functional prefix OR definitions with a terminal three-input exactly-one constraint: h-3 auxiliary bits,M=4h-8,L=9h-18 for h>=4; otherwise aliases direct.",
        "domain_binary": "b=ceil(log2 h), n*b input bits. Each word <=h-1 has z=b-popcount(h-1) clauses, lengths 1+number of higher set bits of h-1 for each zero bit. No domain auxiliaries before width-three splitting.",
        "relation_forbidden": "For each constrained pattern pair with q allowed ordered images and F=h^2-q: F binary clauses,2F occurrences,no auxiliaries.",
        "relation_supports": "q functional AND bits and one support clause: q auxiliary bits,3q+1 clauses,8q occurrences; width-three adds S=max(q-3,0) variables,3S clauses,6S occurrences.",
        "binary_relations": "Per pair with q allowed and F forbidden: forbidden has F clauses of length 2b. Support has q functional OR bits for image mismatches, negated into one support clause: q auxiliaries, q(2b+1)+1 clauses, q(6b+2) occurrences. Every emitted clause of width w>3 adds w-3 variables,3(w-3) clauses,6(w-3) occurrences in 3CNF; an OR gate has one clause of width 2b+1 plus 2b binary clauses.",
        "frontier": "Locally dominated relation forms alias the better form. graph_map_cnf_frontier compares actual (n,m,L,k) vectors of the six corner presets. Integer one-hot counter quotas and per-arc-tag support quotas describe mixed forms; the helper does not enumerate all mixtures or establish a global literature optimum.",
        "count": "Each map determines its one-hot or binary vector and all functional auxiliary values uniquely; no count division.",
        "accounting": "Independent clause/gate-count backend evaluates the complete recipe, without emitting target CNF.",
    },
    "sat_to_precoloring": {
        "construction": "Shared palette OR graph, minus its three redundant fixed-palette edges and isolated fixed palette vertices",
        "sizes": "Base anchored-coloring output (N,M); remove U isolated anchors: n_G=N-U,m_G=M-3,fixed=3-U,witness_bits=2(N-U)",
        "U": "empty-clause source: U=0; otherwise U=3-int(m>0)-int(sum max(width-1,0)>0)-int(n>0)",
        "count": "unique helper colors, no palette permutations",
    },
    "precoloring_to_lists": {
        "sizes": "same graph; each of f precolored vertices has one allowed color and each other vertex has three: list entries=3n-2f, empty lists=0"
    },
    "lists_to_precoloring": {
        "sizes": "Empty list: fixed false precoloring (n=2,m=1,f=2). Otherwise precolor singleton lists in place; add one fixed reference only for a forbidden color without an existing singleton reference.",
        "edges": "For each two-value list add an edge to its forbidden-color reference, deduplicating existing edges. n_out=n+b,f_out=singletons+b,m_out=|E union added_edges|",
        "witness": "append only the b new fixed colors; no palette triangle",
    },
    "lists_to_csp": {
        "sizes": "same n variables; explicit allowed-color domains; one binary table per edge {u,v} with d_u*d_v-|D_u intersect D_v| pairs",
        "payload": "explicit domain/tuple label widths and variable IDs, as in constraint_sizes._csp_summary",
    },
    "csp_to_typed_map": {
        "s": "n+c_active, number of variable and noncomplete-table types; complete tables are removed",
        "local_false": "An empty domain/table emits one isolated pattern vertex and an empty host, both directed",
        "small_cases": "Zero or one active block needs no scaffold: n_G=s,n_H=D+T,m_G=m_H=0.",
        "A": "3+tau(n+T(tau(c_active))) for s>=2, otherwise zero; T(x)=x(x+1)/2, tau(y)=min{x>=0:T(x)>=y}, L=max(A-1,0)",
        "D,T,I,E": "D=sum domain sizes; T=sum distinct allowed rows; I=sum arities; E=sum(arity*row_count)",
        "sizes": "n_G=A+s,m_G=L+2s+I; n_H=A+D+T,m_H=L+2(D+T)+E; both directed",
        "typing": "distinct ordered anchor pairs with gap at least three; all variable starts precede table starts; variable-to-table arcs encode coordinate compatibility",
        "count": "unique full-length directed scaffold fixes all types; every homomorphism is also an induced injective embedding",
    },
    "csp_to_compact_map": {
        "s,V": "s=n+c_active blocks after removing complete tables; sizes d_1,...,d_s are original domain and active allowed-row counts; V=sum d_i",
        "local_false": "An empty domain/table emits one pattern vertex and empty host; k_clique=1, fiber=1",
        "sizes": "n_G=s,m_G=s(s-1)/2; n_H=V,m_H=(V^2-sum d_i^2)/2-sum_j row_count[j]*sum_{v in scope[j]}(domain_size[v]-1); both undirected",
        "fiber": "factorial(s): a size-s clique chooses one vertex per block, in all pattern orders",
        "recovery": "#source=#target/factorial(k_clique), where k_clique=1 on local false cases and otherwise n+c_active; no count oracle or interpolation",
    },
    "graph_map_to_csp": {
        "sizes": "n_G variables, each with explicit domain 0..n_H-1; binary scope for each edge pair, or every pair for injective/induced variants",
        "tables": "allowed ordered image pairs preserve required arcs; injective requires distinct images; induced additionally preserves absent arcs in both directions",
        "payload": "exact counts and per-domain label widths; independent pair predicate enumerates each relation",
    },
}


def environment(entry, p):
    return {"OUT_" + k: v for k, v in predict(entry, p).items()}


def spec(entry):
    target = entry["target"]
    if target in ("sat", "3sat"):
        keys = ("n", "m", "k", "k_bound", "L", "variable_id_bits", "witness_bits")
    elif target == "list-3-coloring":
        keys = tuple(list_parameters(0, 0, 0, 0))
    elif target == "precoloring-extension-3":
        keys = (
            "n_v",
            "m_e",
            "k",
            "b_k",
            "color_bits",
            "witness_bits",
            "precolored",
            "kind",
            "color_permutations",
        )
    elif target == "binary-csp":
        keys = tuple(_csp_summary((), (), "binary-csp"))
    else:
        keys = tuple(mapping_parameters(0, 0, 0, 0, True, target))
    return dict(
        id=entry["id"],
        source=entry["source"],
        target=target,
        counting=entry["counting"],
        definitions=DEFINITIONS[entry["function"]],
        cases=[
            dict(
                condition="all valid source instances",
                destination={k: "OUT_" + k for k in keys},
            )
        ],
        fiber_per_source_witness="factorial(k_clique)"
        if entry["counting"] == "constant_factor"
        else "1",
        optimality_status="explicit_family_alternatives_not_global_literature_optimality",
        predictor="np.encodings.graph_map_sizes.predict",
        evidence="GRAPH_MAPS.md; tests/test_graph_map_family.py",
    )
