"""Exact pre-emission output vectors and source-statistic programs for K25."""

from np.classic import signed_bits
from np.families.models import SubsetSum, width
from np.formulas import _graph
from np.set_sizes import minimal_coverage_profile

FUNCTIONS = (
    "domain_to_cnf",
    "sat_to_subset_sum",
    "numeric_to_ilp",
    "sum_to_knapsack",
    "sum_to_partition",
    "sum_to_partition_reference",
    "partition_to_sum",
    "sat_to_maxsat",
    "sat_to_dominating",
    "dominating_to_cover",
    "exact_to_steiner",
    "cut_to_ilp",
    "cycle_to_st_path",
    "st_path_to_cycle",
    "cycle_to_directed_path",
    "directed_cycle_to_undirected_path",
    "sat_to_coloring",
    "color_inclusion",
    "sat_to_cut",
    "undirected_to_directed_counted",
)


def ilp_vector(n, rows, rhs):
    m = len(rhs)
    a = signed_bits(x for row in rows for x in row)
    b = signed_bits(rhs)
    return dict(
        n=n,
        m=m,
        nnz=sum(x != 0 for row in rows for x in row),
        b_A=a,
        b_rhs=b,
        integer_payload_bits=n * m * a + m * b,
        signed=True,
        representation="dense",
        witness_bits=n,
    )


def sum_vector(items, target, bits=None):
    n = len(items)
    a = width(items) if bits is None else bits
    b = width((target,))
    return dict(
        n=n,
        T=target,
        b_a=a,
        b_T=b,
        integer_payload_bits=n * a + b,
        witness_bits=n,
        indexed_items=True,
    )


def path_vector(n, e, directed, *, s=None, t=None):
    p = _graph(n, e, directed)
    p.pop("cycle_rotation")
    p.pop("cycle_reversal")
    p.update(
        endpoints="free",
        path_reversal="retained" if directed else "quotiented",
        empty_path="one_witness",
    )
    if s is not None:
        p.update(endpoints="specified", s=s, t=t, empty_path="not_in_domain")
    return p


def predict(entry, p):
    fn = entry["function"]
    op = entry.get("options", {})
    if fn == "domain_to_cnf":
        from np.encodings.functional import statistics

        return statistics(p, **op)[0]
    if fn == "undirected_to_directed_counted":
        return (
            _graph(0, 0, True)
            if p.nvertices < 3
            else _graph(p.nvertices, 2 * len(p.edges), True)
        )
    if fn == "sat_to_subset_sum":
        from np.transforms.numeric import sat_sum_data

        values, target, _, _ = sat_sum_data(p)
        return sum_vector(values, target)
    if fn == "numeric_to_ilp":
        if isinstance(p, SubsetSum):
            return ilp_vector(
                len(p.items),
                (p.items, tuple(-a for a in p.items)),
                (p.target, -p.target),
            )
        return ilp_vector(
            len(p.weights),
            (p.weights, tuple(-a for a in p.profits)),
            (p.capacity, -p.goal),
        )
    if fn == "sum_to_knapsack":
        return dict(
            n=len(p.items),
            W=p.target,
            P=p.target,
            b_w=p.item_bits,
            b_p=p.item_bits,
            b_W=p.target_bits,
            b_P=p.target_bits,
            integer_payload_bits=2 * len(p.items) * p.item_bits + 2 * p.target_bits,
            witness_bits=len(p.items),
            indexed_items=True,
        )
    if fn in ('sum_to_partition','sum_to_partition_reference'):
        from np.encodings.partition_forward import partition_plan,reference_plan
        return (reference_plan(p) if fn=='sum_to_partition_reference' else partition_plan(p)).parameters
    if fn == "partition_to_sum":
        if not p.items:
            return sum_vector((), 0)
        if sum(p.items) % 2:
            return sum_vector((), 1)
        items,target=p.items[1:],sum(p.items)//2
        if target>sum(items):
            return sum_vector((),1)
        return sum_vector(items,target)
    if fn == "sat_to_maxsat":
        if not op.get("weighted"):
            return p.parameters | dict(
                q=len(p.clauses), b_q=signed_bits((len(p.clauses),))
            )
        return p.parameters | dict(
            B=0,
            b_w=1,
            b_B=1,
            m_h=len(p.clauses),
            m_s=0,
            integer_payload_bits=2 * len(p.clauses) + 1,
        )
    if fn == "sat_to_dominating":
        n = 4 * p.nvars + len(p.clauses)
        return dict(
            n_v=n,
            m_e=5 * p.nvars + sum(len(set(c)) for c in p.clauses),
            k=p.nvars,
            b_k=signed_bits((p.nvars,)),
            witness_bits=n,
            neighborhood="closed",
        )
    if fn == "dominating_to_cover":
        n = p.graph.nvertices
        e = len(p.graph.edges)
        d = max(map(len, p.graph.adjacency), default=-1) + 1
        if op.get("compact"):
            profile = minimal_coverage_profile(
                ((vertex,) + adjacent for vertex,adjacent in enumerate(p.graph.adjacency)), n
            )
            universe = profile["obligations"]
            incidences = profile["incidences"]
            row_max = profile["max_frequency"]
            frequency_max = profile["max_support"]
            empty = profile["unused_coordinates"]
        else:
            universe,incidences,row_max,frequency_max,empty = n,n+2*e,d,d,0
        return dict(
            u=universe,
            t=n,
            I=incidences,
            s_max=row_max,
            f_max=frequency_max,
            n_empty=empty,
            element_id_bits=max(1, (universe - 1).bit_length()),
            set_id_bits=max(1, (n - 1).bit_length()),
            indexed_sets=True,
            k=p.threshold,
            b_k=signed_bits((p.threshold,)),
            kind="set-cover",
            witness_bits=n,
        )
    if fn == "exact_to_steiner":
        u = p.universe
        t = len(p.sets)
        inc = sum(map(len, p.sets))
        b = width((max(map(len, p.sets), default=0), u + 1 if inc else 0))
        budget = u * (u + 2)
        bb = width((budget,))
        return dict(
            n_v=1 + u + t,
            m_e=t + inc,
            r=u + 1,
            B=budget,
            b_w=b,
            b_B=bb,
            integer_payload_bits=(t + inc) * b + bb,
            witness_bits=t + inc,
            witness="edge_subset_tree",
            zero_edges="one_if_at_most_one_terminal",
        )
    if fn == "cut_to_ilp":
        n = p.graph.nvertices
        e = len(p.graph.edges)
        N = n + e
        M = 4 * e + 1 + int(n > 0)
        ba = 2 if n else 1
        br = signed_bits(
            (0, 2, -p.threshold) if e else (0, -p.threshold) if n else (-p.threshold,)
        )
        return dict(
            n=N,
            m=M,
            nnz=13 * e + int(n > 0),
            b_A=ba,
            b_rhs=br,
            integer_payload_bits=N * M * ba + M * br,
            signed=True,
            representation="dense",
            witness_bits=N,
        )
    if fn in (
        "cycle_to_st_path",
        "cycle_to_directed_path",
        "directed_cycle_to_undirected_path",
    ):
        n = p.nvertices
        e = len(p.edges)
        if fn == "directed_cycle_to_undirected_path":
            return (
                path_vector(2, 0, False)
                if n < 2
                else path_vector(3 * n + 1, 2 * n + e, False)
            )
        nout = 2 if n < 2 else n + 1
        eout = 0 if n < 2 else e
        return (
            path_vector(nout, eout, True, s=0, t=nout - 1)
            if fn == "cycle_to_st_path"
            else path_vector(nout, eout, True)
        )
    if fn == "st_path_to_cycle":
        graph = p.graph
        n = graph.nvertices
        start, finish = p.start, p.end
        if n > 1 and start == finish:
            return _graph(0, 0, True)
        outgoing = sum(u == finish for u, _ in graph.edges)
        incoming = sum(v == start for _, v in graph.edges)
        overlap = (finish, start) in graph.edges
        direct = n > 2 and (start, finish) in graph.edges
        return _graph(n + 1, len(graph.edges) - outgoing - incoming + overlap - direct + 2, True)
    if fn == "sat_to_coloring":
        if any(not c for c in p.clauses):
            n, e = 4, 6
        else:
            neg = len({-x for c in p.clauses for x in c if x < 0})
            g = sum(max(len(c) - 1, 0) for c in p.clauses)
            n = 3 + p.nvars + neg + 4 * g
            e = (
                3
                + p.nvars
                + 2 * neg
                + 10 * g
                + len({c[0] for c in p.clauses if len(c) == 1})
                + sum(len(c) >= 2 for c in p.clauses)
            )
        return dict(
            n_v=n,
            m_e=e,
            k=3,
            b_k=2,
            color_bits=2,
            witness_bits=2 * n,
            precolored=3 if op["target_id"].startswith("anchored-") else 0,
            kind=op["target_id"],
            color_permutations="quotiented"
            if op["target_id"].startswith("normalized-")
            else "retained",
        )
    if fn == "color_inclusion":
        return p.parameters | dict(kind=op["target_id"])
    if fn == "sat_to_cut":
        from np.transforms.cuts import cut_recipe

        r = cut_recipe(p)
        if r["case"] == "false":
            n, e, k = 0, 0, 1
        elif r["case"] == "units":
            n = p.nvars + 1 + len(r["negative"])
            e = len(r["positive"]) + 2 * len(r["negative"])
            k = e
        else:
            a, b, M = r["clones_positive"], r["clones_negative"], r["priority"]
            n = 1 + r["variables"] + a + b + M * (a + 2 * b)
            e = r["direct"] + a + b + M * (2 * a + 3 * b)
            k = r["threshold"]
        return dict(
            n_v=n,
            m_e=e,
            k=k,
            b_k=signed_bits((k,)),
            witness_bits=n,
            complementation="quotiented_first_false",
        )
    raise ValueError(fn)


DEFINITIONS = {
    "undirected_to_directed_counted": {
        "map": "v<3: empty false graph; otherwise v_out=v, a_out=2e; two orientations per unoriented tour",
        "preferred_scenario": "minimum degree>=4: compare against H07. The exact H07 target is smaller at degrees two and three and uses the empty graph below degree two",
    },
    "domain_to_cnf": {
        "recipe": "verifier25.plan is a straight-line source-dependent Boolean circuit; no solution search or target construction in the arithmetic evaluator",
        "cost_algebra": "(new variables,clauses,literals): constant=(1,1,1); AND=(1,3,7); XOR=(1,4,12); OR(d>0)=(1,d+1,3d+1); each width-w clause split adds (S,3S,6S), S=max(w-3,0); W-bit adder=(5W,17W,45W); comparator=(W-1,3(W-1)+Z,7(W-1)+2Z), Z=W-popcount(B)",
        "input_shapes": "path matrix n^2; colors n*color_bits (binary palette, never unary k); MaxSAT n; Steiner e edge bits",
        "program_scope": "All source coefficients, clause widths, degree sequences, binary bounds and zero/constant cases are read by the finite source-statistic program. Full recurrence, not a claimed polynomial in n,m,k alone.",
    },
    "sat_to_subset_sum": {
        "q": "bit_length(max(k-1,0)); minimal q with 2^q >= k",
        "C": "2^q",
        "radix": "max(3,k+C)",
        "items": "2n+q*m; false/true pairs carry a private variable digit and raw signed clause occurrence digits; q binary slack items per clause",
        "target": "variable digits 1, clause digits C",
        "bits": "actual bit_length of these explicit radix integers; target and item widths recorded separately",
    },
    "sum_to_partition": {
        "statistics": "S=sum(a), z=count(0), R=max(T,max(0,S-T)), C=R+1, H=C*(2^z-1), M=max(a,default=0)",
        "out_of_range": "T>S: items=(1), n_out=1,b_a=1,payload=1; both model sets empty",
        "empty_true": "n=0,T=0: items=(),n_out=0,b_a=1,payload=0; raw factor1",
        "three_free": "a=(0,0,0),T=0: items=(1,1,2,2,2,3,3),n_out=7,b_a=2,payload=14; all eight ordinary models bijective",
        "positive_expansion": "keep positive source items in order; jth zero becomes (C*2^j,C*2^j); N=n+z,T'=T+H,S'=S+2H",
        "unbalanced": "2T!=S: prepend abs(S-2T) to expansion; n_out=n+z+1; complement expanded bits when 2T<S, retain when S<2T",
        "balanced": "2T=S: compare (S-T+H+1,T+H+1)+expansion and (1,1)+2*expansion by actual n_out*b_a; n_out=n+z+2; tie chooses reference",
        "fields": "b_a=max(1,bit_length(max(emitted_items,default=0))); payload=n_out*b_a; witness_bits=n_out",
        "convention": "first bit false; exact normalized counts; raw count=(1 if n_out=0 else 2)*source count, with exact division",
        "scope": "Actual constructor vectors, both ordinary inverses and scoped bounds; not an unrestricted transformation optimum",
    },
    "sum_to_partition_reference": {
        "out_of_range": "T>S: fixed (1)",
        "items": "Historical ternary zero pairs ((S+1)*3^j,(S+1)*3^j), then two positive anchors; feasible N=n+z+2",
        "convention": "Frozen unregistered reference, including empty true output (1,1); normalized exact and raw factor2",
    },
    "partition_to_sum": {
        "odd_total": "no items,target1",
        "empty": "no items,target0",
        "even_nonempty": "B=source items[1:],T=S/2; if T>sum(B), emit B=[],T=1; otherwise retain B,T. Canonical first-false source witness.",
        "fields": "n_out=len(B); b_a=max(1,bit_length(max(B,default=0))); b_T=max(1,bit_length(T)); integer_payload_bits=n_out*b_a+b_T; witness_bits=n_out; indexed_items=True. Empty and odd branches have b_a=b_T=1.",
        "count": "One ordinary target witness per normalized source witness. The raw oriented source instead has q times the target count, q=1 when empty and q=2 otherwise; recovery in that view multiplies by q.",
    },
    "numeric_to_ilp": {
        "subset_sum": "two opposite rows a*x<=T,-a*x<=-T",
        "knapsack": "weight row<=W and negative profit row<=-P",
        "widths": "actual minimal signed coefficient and RHS widths",
    },
    "sum_to_knapsack": {
        "map": "weights=profits=source items, capacity=goal=T; widths retained"
    },
    "sat_to_maxsat": {
        "map": "same n,m,k,L and assignments; threshold=m, or all clauses hard with weight0 and budget0"
    },
    "sat_to_dominating": {
        "n_v": "4n+m",
        "m_e": "5n+sum distinct signed literals per clause",
        "k": "n",
        "proof": "each variable pair has two private twins; budget forces exactly one literal per variable and no other selections",
    },
    "dominating_to_cover": {
        "u=t": "n_v_s",
        "I": "n_v_s+2m_e_s",
        "s_max=f_max": "1+maximum degree, 0 for no vertices",
        "map": "indexed closed neighborhoods, threshold retained",
    },
    "exact_to_steiner": {
        "n_v": "1+t+u",
        "m_e": "t+I",
        "r": "u+1",
        "root_set_weight": "source set size",
        "incidence_weight": "u+1",
        "B": "u*(u+2)",
        "proof": "one excess incidence costs more than the root-edge allowance; remaining budget forces a disjoint exact cover",
    },
    "cut_to_ilp": {
        "n": "v+e",
        "m": "4e+1+int(v>0)",
        "nnz": "13e+int(v>0)",
        "map": "functional XOR inequalities per edge, first side bit0, cut threshold",
    },
    "cycle_to_st_path": {
        "case": "v<2: fixed two-vertex edgeless false path; otherwise v+1 vertices, e arcs; split vertex0 into start0/endv"
    },
    "cycle_to_directed_path": {
        "case": "same split; unrestricted path endpoints are forced by zero indegree/outdegree"
    },
    "st_path_to_cycle": {
        "case": "s=t and v>1: empty false graph; otherwise v+1 vertices, a-filtered+2 arcs; mandatory t-new-s return"
    },
    "directed_cycle_to_undirected_path": {
        "case": "v<2: two isolated vertices; otherwise v_out=3v+1,e_out=2v+a",
        "map": "in-mid-out paths, cut mandatory edge(0,1), attach a leaf at 0; port 1 already has degree one",
    },
    "sat_to_coloring": {
        "G": "sum max(width-1,0)",
        "r": "number of distinct negatively occurring variables",
        "V": "empty clause:4; otherwise 3+n+r+4G",
        "E": "empty clause:6; otherwise 3+n+2r+10G+distinct_unit_literals+number_of_long_clauses",
        "palette": "three fixed reference vertices; 9-edge unique OR core plus 3 wire/base edges and triangle gives 15-edge OR graph",
        "factor": "raw labeled target:6; normalized/precolored target:1",
    },
    "color_inclusion": {
        "map": "same graph,palette,witnesses; explicit 3-coloring to variable-palette relation"
    },
    "sat_to_cut": {
        "units": "empty/contradictory units: false graph; otherwise V=n+1+negative_units,E=positive_units+2negative_units,k=E",
        "quadratic": "functional OR penalty AND(not a,not b,not z); E>=0 and E=0 exactly for satisfying functional extensions",
        "signed_cut": "S=2constant-2E; divide coefficients and threshold by common gcd; let Lpos/Lneg be signed coefficient masses, CP/CN clone counts, D direct positive unit edges, M=Lpos+Lneg+1",
        "V": "1+Boolean_variables+CP+CN+M*(CP+2CN)",
        "E": "D+CP+CN+M*(2CP+3CN)",
        "k": "M*(2CP+3CN)+scaled_2constant+Lneg",
        "extension": "every signed clone wire has one maximum coloring and a gap M; invalid wires cannot reach k",
    },
}


def environment(entry, p):
    result = predict(entry, p)
    return {"OUT_" + key: value for key, value in result.items()}


def fields_for(target):
    # Shape keys depend on the target relation, not on emitted instances.
    keys = {
        "sat": ("n", "m", "L", "k", "k_bound", "variable_id_bits", "witness_bits"),
        "3sat": ("n", "m", "L", "k", "k_bound", "variable_id_bits", "witness_bits"),
        "binary-ilp": (
            "n",
            "m",
            "nnz",
            "b_A",
            "b_rhs",
            "integer_payload_bits",
            "signed",
            "representation",
            "witness_bits",
        ),
        "subset-sum": (
            "n",
            "T",
            "b_a",
            "b_T",
            "integer_payload_bits",
            "witness_bits",
            "indexed_items",
        ),
        "knapsack": (
            "n",
            "W",
            "P",
            "b_w",
            "b_p",
            "b_W",
            "b_P",
            "integer_payload_bits",
            "witness_bits",
            "indexed_items",
        ),
        "partition": (
            "n",
            "b_a",
            "integer_payload_bits",
            "witness_bits",
            "indexed_items",
            "complementation",
            "empty_partition",
        ),
        "dominating-set": ("n_v", "m_e", "k", "b_k", "witness_bits", "neighborhood"),
        "max-cut": ("n_v", "m_e", "k", "b_k", "witness_bits", "complementation"),
        "set-cover": (
            "u",
            "t",
            "I",
            "s_max",
            "f_max",
            "n_empty",
            "element_id_bits",
            "set_id_bits",
            "indexed_sets",
            "k",
            "b_k",
            "kind",
            "witness_bits",
        ),
        "steiner-tree": (
            "n_v",
            "m_e",
            "r",
            "B",
            "b_w",
            "b_B",
            "integer_payload_bits",
            "witness_bits",
            "witness",
            "zero_edges",
        ),
    }
    if "coloring" in target:
        fields = (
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
    elif target in ("maxsat", "weighted-partial-maxsat"):
        fields = ("n", "m", "k", "k_bound", "L", "variable_id_bits", "witness_bits") + (
            ("q", "b_q")
            if target == "maxsat"
            else ("B", "b_w", "b_B", "m_h", "m_s", "integer_payload_bits")
        )
    elif target.endswith("hamiltonian-path"):
        directed = target != "undirected-hamiltonian-path"
        fields = (
            "n_v",
            "m_a" if directed else "m_e",
            "directed",
            "vertex_id_bits",
            "loops",
            "parallel_edges",
            "endpoints",
            "path_reversal",
            "empty_path",
        ) + (("s", "t") if target.startswith("st-") else ())
    elif target == "directed-hamiltonian-cycle":
        fields = tuple(_graph(0, 0, True))
    else:
        fields = keys[target]
    return fields


def spec(entry):
    target = entry["target"]
    fields = fields_for(target)
    definitions = DEFINITIONS[entry["function"]]
    if entry["function"] == "dominating_to_cover" and entry.get("options", {}).get("compact"):
        definitions = {
            "F": "distinct inclusion-minimal closed neighborhoods",
            "u": "|F|",
            "t": "n_v_s",
            "I": "sum_{A in F} |A|",
            "s_max": "maximum number of supports in F containing a given source vertex, default 0",
            "f_max": "maximum support size in F, default 0",
            "n_empty": "number of source vertices in no support in F",
            "map": "ordered retained obligations, original indexed membership coordinates and threshold",
        }
    return dict(
        id=entry["id"],
        source=entry["source"],
        target=target,
        counting=entry["counting"],
        definitions=definitions,
        cases=[
            dict(
                condition="all valid source instances",
                destination={k: "OUT_" + k for k in fields},
            )
        ],
        fiber_per_source_witness=str(
            entry.get(
                "count_factor",
                2 if entry["function"] == "undirected_to_directed_counted" else 6,
            )
        )
        if entry["counting"] == "constant_factor"
        else "1",
        optimality_status="explicit_baseline_and_cost_program_not_global_optimum",
        predictor="np.encodings.size_maps.predict",
        evidence="K25.md; tests/test_k25.py",
    )
