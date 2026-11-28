"""Independent incidence, intersection and perfect-matching parameter maps."""

from collections import Counter
from itertools import combinations
from np.classic import signed_bits

FUNCTIONS = (
    "packing_to_independent",
    "independent_to_packing",
    "x3c_to_exact",
    "x3c_to_cnf",
    "perfect_matching_to_x3c",
    "perfect_to_matching",
    "matching_to_packing",
    "x3c_to_packing",
    "set_relation_to_ilp",
    "exact_one_to_perfect_matching",
)


def cover_parameters(u, rows):
    t = len(rows)
    frequencies = Counter(x for row in rows for x in row)
    return dict(
        u=u,
        t=t,
        I=sum(map(len, rows)),
        s_max=max(map(len, rows), default=0),
        n_empty=sum(not row for row in rows),
        f_max=max(frequencies.values(), default=0),
        element_id_bits=max(1, (u - 1).bit_length()),
        set_id_bits=max(1, (t - 1).bit_length()),
        indexed_sets=True,
        witness_bits=t,
    )


def matching_parameters(sizes, t, threshold, perfect):
    widths = tuple(max(1, (n - 1).bit_length()) for n in sizes)
    return dict(
        n_X=sizes[0],
        n_Y=sizes[1],
        n_Z=sizes[2],
        t=t,
        I=3 * t,
        k=threshold,
        b_k=signed_bits((threshold,)),
        part_id_bits=widths,
        coordinate_payload_bits=t * sum(widths),
        witness_bits=t,
        distinct_triples=True,
        perfect=perfect,
        threshold_semantics="equal_part_size" if perfect else "at_least",
        kind="perfect-3-dimensional-matching" if perfect else "3-dimensional-matching",
    )


def predict(entry, p):
    fn, options = entry["function"], entry.get("options", {})
    if fn == "exact_one_to_perfect_matching":
        unused = p.nvars - len({abs(x) for row in p.clauses for x in row})
        m = len(p.clauses)
        q = 4 * m + 2 * unused
        return matching_parameters((q,) * 3, 9 * m + 4 * unused, q, True)
    if fn == "perfect_to_matching":
        return matching_parameters(
            (p.part_size,) * 3, len(p.triples), p.part_size, False
        )
    if fn == "independent_to_packing":
        n, m = p.graph.nvertices, len(p.graph.edges)
        degree = [0] * n
        for a, b in p.graph.edges:
            degree[a] += 1
            degree[b] += 1
        out = dict(
            u=m,
            t=n,
            I=2 * m,
            s_max=max(degree, default=0),
            n_empty=degree.count(0),
            f_max=2 if m else 0,
            element_id_bits=max(1, (m - 1).bit_length()),
            set_id_bits=max(1, (n - 1).bit_length()),
            indexed_sets=True,
            witness_bits=n,
        )
        k = p.threshold
    elif fn == "packing_to_independent":
        n = len(p.sets)
        k = p.threshold
        edges = sum(
            any(x in p.sets[j] for x in p.sets[i]) for i, j in combinations(range(n), 2)
        )
        return dict(
            n_v=n,
            m_e=edges,
            k=k,
            b_k=signed_bits((k,)),
            kind="independent-set",
            threshold_semantics="at_least",
            vertex_id_bits=max(1, (n - 1).bit_length()),
            witness_bits=n,
        )
    elif fn == "x3c_to_cnf":
        from np.classic_sizes import predict as column_predict

        return column_predict(
            dict(
                function="exact_cover_to_cnf", options=options, target=entry["target"]
            ),
            p,
        )
    else:
        if hasattr(p, "triples"):
            x, y, z = p.part_sizes
            rows = tuple((a, x + b, x + y + c) for a, b, c in p.triples)
            u = x + y + z
        else:
            rows, u = p.sets, p.universe
        out = cover_parameters(u, rows)
        if fn == "x3c_to_exact":
            return out
        if fn == "perfect_matching_to_x3c":
            return dict(**out, q=u // 3, uniformity=3, distinct_rows=True, kind="x3c")
        if fn == "set_relation_to_ilp":
            exact = entry["source"] in ("x3c", "perfect-3-dimensional-matching")
            n, I = len(rows), sum(map(len, rows))
            frequencies = Counter(i for row in rows for i in row)
            if (exact and len(frequencies) != u) or (not exact and p.threshold > n):
                return dict(
                    n=0,
                    m=1,
                    nnz=0,
                    b_A=1,
                    b_rhs=1,
                    integer_payload_bits=1,
                    signed=True,
                    representation="dense",
                    witness_bits=0,
                )
            column_masks = {}
            for j, row in enumerate(rows):
                for i in row:
                    column_masks[i] = column_masks.get(i, 0) | (1 << j)
            support_sizes = tuple(
                mask.bit_count() for mask in set(column_masks.values())
            )
            g = sum(f >= 2 for f in support_sizes)
            cap_I = sum(f for f in support_sizes if f >= 2)
            a = len(support_sizes)
            distinct_I = sum(support_sizes)
            cardinal = int(not exact and p.threshold > 0)
            m = g + (a if exact else cardinal)
            nz = cap_I + (distinct_I if exact else cardinal * n)
            rhs = (1,) * g + (
                (-1,) * u if exact else (-p.threshold,) if cardinal else ()
            )
            ba, br = (2 if g else 1), signed_bits(rhs)
            return dict(
                n=n,
                m=m,
                nnz=nz,
                b_A=ba,
                b_rhs=br,
                integer_payload_bits=n * m * ba + m * br,
                signed=True,
                representation="dense",
                witness_bits=n,
            )
        k = u // 3 if fn == "x3c_to_packing" else p.threshold
    return dict(
        **out,
        k=k,
        b_k=signed_bits((k,)),
        threshold_semantics="at_least",
        kind="set-packing",
    )


DEFINITIONS = {
    "packing_to_independent": "One vertex per indexed row; one edge per pair with nonempty intersection. k is unchanged. Equal empty rows remain independent vertices.",
    "independent_to_packing": "Universe is the m source edges. Row v contains its incident edge IDs: t=n,I=2m,max row size=maximum degree,f_max=2 when m>0. Isolated vertices become distinct empty rows. k unchanged.",
    "x3c_to_exact": "Same u, distinct three-element rows and membership vector; exact-cover target has I=3t, no empty rows, column frequencies retained.",
    "x3c_to_cnf": "Same direct column encoding as indexed exact cover. A missing element gives the fixed false CNF. Otherwise retain all indexed row bits and use the per-column unique-extension formulas in classic_sizes.",
    "perfect_matching_to_x3c": "Offset coordinates into disjoint ranges of size q each: u=3q,t=|T|,I=3t,s_max=3 when t>0. Distinct triples give distinct three-element rows.",
    "perfect_to_matching": "Same triples and balanced parts; threshold k=q forces every feasible matching to have exactly q triples, hence be perfect.",
    "matching_to_packing": "Universe size n_X+n_Y+n_Z; one distinct 3-element row per triple, coordinate ranges disjoint. Threshold k unchanged.",
    "x3c_to_packing": "Same rows and universe; k=u/3. Disjoint triples of cardinality at least k necessarily cover the entire universe.",
    "set_relation_to_ilp": "First merge columns with identical row supports; a is the number of resulting nonempty support classes, g counts classes of size at least two, J is their summed size, and I_distinct sums all support sizes. Packing/threshold-3DM: m=g+[k>0], nnz=J+t*[k>0]; unused and singleton capacity columns and a nonpositive cardinality bound are redundant. X3C/perfect-3DM: m=g+a,nnz=J+I_distinct; singleton equalities need only the negative half. Missing exact-cover columns or k>t emit fixed false n=0,m=1,nnz=0,b_A=b_rhs=1. Otherwise n=t,b_A=2 iff g>0, RHS width is minimal signed width; dense payload n*m*b_A+m*b_rhs.",
    "exact_one_to_perfect_matching": "m clauses, z unused original variables. q=n_X=n_Y=n_Z=4m+2z; t=9m+4z; I=3t. Coordinate IDs need max(1,bit_length(q-1)) bits each; witness is t row-selection bits. Two variable-cycle triples and one clause-filler triple per occurrence, plus four triples on two elements per part per unused variable. Ordinary distinct triples; no linear-intersection promise.",
}


def environment(entry, p):
    return {"OUT_" + key: value for key, value in predict(entry, p).items()}


def spec(entry):
    target = entry["target"]
    if target in ("sat", "3sat"):
        keys = ("n", "m", "L", "k", "k_bound", "variable_id_bits", "witness_bits")
    elif target == "binary-ilp":
        keys = (
            "n",
            "m",
            "nnz",
            "b_A",
            "b_rhs",
            "integer_payload_bits",
            "signed",
            "representation",
            "witness_bits",
        )
    elif target == "independent-set":
        keys = (
            "n_v",
            "m_e",
            "k",
            "b_k",
            "kind",
            "threshold_semantics",
            "vertex_id_bits",
            "witness_bits",
        )
    elif "dimensional-matching" in target:
        keys = tuple(
            matching_parameters((0, 0, 0), 0, 0, target.startswith("perfect-"))
        )
    else:
        keys = tuple(cover_parameters(0, ()))
        if target == "set-packing":
            keys += ("k", "b_k", "threshold_semantics", "kind")
        if target == "x3c":
            keys += ("q", "uniformity", "distinct_rows", "kind")
    return dict(
        id=entry["id"],
        source=entry["source"],
        target=target,
        counting="bijective",
        definitions={"construction": DEFINITIONS[entry["function"]]},
        cases=[
            dict(
                condition="all valid source instances",
                destination={k: "OUT_" + k for k in keys},
            )
        ],
        fiber_per_source_witness="1",
        optimality_status="exact_local_accounting_not_global_optimality",
        predictor="np.encodings.set_matching_sizes.predict",
        evidence="SET_MATCHING.md; tests/test_set_matching.py",
    )
