"""Exact source-statistic maps for the Boolean constraint family."""

from np.formulas import _cnf

FUNCTIONS = (
    "triple_to_cnf",
    "sat_to_exact_one",
    "exact_one_positive",
    "triple_inclusion",
    "sat_to_nae",
    "nae_positive",
    "sat_to_circuit",
    "circuit_to_cnf",
)


def triple_parameters(n, m, kind):
    positive = "positive-" in kind
    distinct = positive and "nae-" in kind
    return dict(
        n=n,
        m=m,
        k=3 if m else 0,
        L=3 * m,
        kind=kind,
        positive=positive,
        distinct_variables=distinct,
        complementation="quotiented_first_false"
        if kind.startswith("normalized-")
        else "retained",
        variable_id_bits=max(1, n.bit_length()),
        witness_bits=n,
    )


def predict(entry, p):
    fn = entry["function"]
    options = entry.get("options", {})
    target = entry["target"]
    if fn == "triple_to_cnf":
        from np.families.boolean import zero_certificate

        if zero_certificate(p):
            return _cnf(0, 1, 0, 0)
        extra = int(p.normalized and p.nvars > 0)
        m = (4 if p.exact_one else 2) * len(p.clauses) + extra
        literals = (9 if p.exact_one else 6) * len(p.clauses) + extra
        return _cnf(p.nvars, m, 3 if p.clauses else 1 if extra else 0, literals)
    if fn == "sat_to_exact_one":
        if any(not c for c in p.clauses):
            n, m = 1, 1
        elif not p.clauses:
            n, m = p.nvars, 0
        else:
            g = sum(max(len(c) - 1, 0) for c in p.clauses)
            n = p.nvars + 2 + 4 * g
            m = 1 + len(p.clauses) + 3 * g
        return triple_parameters(n, m, target)
    if fn == "exact_one_positive":
        r = len({-x for c in p.clauses for x in c if x < 0})
        return triple_parameters(
            p.nvars + r + 2 if r else p.nvars,
            len(p.clauses) + r + 1 if r else len(p.clauses),
            target,
        )
    if fn == "triple_inclusion":
        return triple_parameters(p.nvars, len(p.clauses), target)
    if fn == "sat_to_nae":
        if any(not c for c in p.clauses):
            n, m = 1, 1
        else:
            g = sum(max(len(c) - 1, 0) for c in p.clauses)
            n = p.nvars + 1 + g
            m = len(p.clauses) + 3 * g
        return triple_parameters(n, m, target)
    if fn == "nae_positive":
        clean = tuple(c for c in p.clauses if not any(-x in c for x in c))
        if any(len(set(c)) == 1 for c in clean):
            n, m = 5, 10
        else:
            r = len({-x for c in clean for x in c if x < 0})
            b = sum(len(set(c)) == 2 for c in clean)
            t = sum(len(set(c)) == 3 for c in clean)
            n = p.nvars + r + 4 if r or b else p.nvars
            m = 9 + 2 * r + 2 * b + t if r or b else t
        return triple_parameters(n, m, target)
    if fn == "sat_to_circuit":
        if any(not c for c in p.clauses):
            n, g, w, fan, output = 0, 0, 0, 0, False
        elif not p.clauses:
            n, g, w, fan, output = p.nvars, 0, 0, 0, True
        else:
            r = len({-x for c in p.clauses for x in c if x < 0})
            long = [len(c) for c in p.clauses if len(c) > 1]
            m = len(p.clauses)
            n = p.nvars
            g = r + len(long) + int(m > 1)
            w = r + sum(long) + (m if m > 1 else 0)
            fan = max([int(r > 0), m if m > 1 else 0] + long)
            output = (
                n + g - 1
                if long or m > 1
                else n
                if p.clauses[0][0] < 0
                else p.clauses[0][0] - 1
            )
        return dict(
            n=n,
            g=g,
            wires=w,
            fan_in=fan,
            output=output,
            output_kind="constant" if type(output) is bool else "node",
            node_id_bits=max(1, (n + g - 1).bit_length()),
            witness_bits=n,
        )
    if fn == "circuit_to_cnf":
        from .functional import ArithmeticCircuit
        from np.transforms.boolean import circuit_plan

        return circuit_plan(p, ArithmeticCircuit, **options).parameters
    raise ValueError(fn)


DEFINITIONS = {
    "triple_to_cnf": {
        "zero_certificate": "R(l,l,l) and a complete five-vertex monochromatic-forbidden hypergraph emit n=0,m=1,k=L=0; source-table and pigeonhole certificates, no solver call",
        "exact_one": "otherwise n unchanged; M=4m,L=9m; one at-least-one and three pair exclusions per occurrence triple",
        "NAE": "n unchanged; M=2m,L=6m; clause and its sign complement",
        "normalization": "add one negative unit when n>0 and the explicitly normalized relation is selected",
    },
    "sat_to_exact_one": {
        "G": "sum max(width-1,0)",
        "ordinary": "n_out=n+2+4G,m_out=1+m+3G; OR triples (a,-z,u),(b,-z,v),(u,v,w)",
        "empty_conjunction": "n_out=n,m_out=0",
        "empty_clause": "fixed unsatisfiable R(x,x,x): n_out=m_out=1",
    },
    "exact_one_positive": {
        "r": "distinct negatively used variables",
        "map": "r=0: unchanged; otherwise n_out=n+r+2,m_out=m+r+1; one complement wire per negative variable and one forced false/true pair",
    },
    "triple_inclusion": {
        "map": "unchanged variables and clauses; only a checked restriction inclusion"
    },
    "sat_to_nae": {
        "G": "sum max(width-1,0)",
        "ordinary": "n_out=n+1+G,m_out=m+3G; NAE(a,b,-z),NAE(-a,z,F),NAE(-b,z,F)",
        "empty_clause": "fixed NAE(F,F,F), one variable/one triple",
        "factor": "raw target has two reference-bit phases; explicitly normalized target has one",
    },
    "nae_positive": {
        "cleaning": "drop triples containing opposite literals; one distinct literal makes the source impossible",
        "r,b,t": "distinct negative variables; binary-support triples; ternary-support triples after tautology removal",
        "ordinary": "if r+b=0: n_out=n,m_out=t; else n_out=n+r+4,m_out=9+2r+2b+t",
        "anchor": "first source variable fixes the phase of a 5-vertex,9-hyperedge unique bipartition; no extra global phase",
        "false_case": "complete 3-uniform hypergraph on five vertices: n_out=5,m_out=10",
    },
    "sat_to_circuit": {
        "r,h": "distinct negatively occurring variables; number of clauses of width>=2",
        "ordinary": "n_out=n,g=r+h+int(m>1),wires=r+sum long widths+(m if m>1 else 0); input-only witnesses",
        "constant_cases": "empty clause: constant false with zero inputs; no clauses: constant true retaining all n inputs",
    },
    "circuit_to_cnf": {
        "recipe": "reachable-gate functional compiler; aliases for NOT and unary AND/OR, constants shared, unused original inputs retained",
        "costs": "same independently counted gate algebra as encodings.functional; arbitrary AND folds binary; arbitrary OR has one full definition; final output unit; width-three splits are counted exactly",
        "constant_output": "true retains n input bits and no clauses; false emits the fixed empty clause",
    },
}


def environment(entry, p):
    return {"OUT_" + k: v for k, v in predict(entry, p).items()}


def spec(entry):
    target = entry["target"]
    if target in ("sat", "3sat"):
        keys = ("n", "m", "k", "k_bound", "L", "variable_id_bits", "witness_bits")
    elif target == "circuit-sat":
        keys = (
            "n",
            "g",
            "wires",
            "fan_in",
            "output",
            "output_kind",
            "node_id_bits",
            "witness_bits",
        )
    else:
        keys = tuple(triple_parameters(0, 0, target))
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
        fiber_per_source_witness="2" if entry["counting"] == "constant_factor" else "1",
        optimality_status="explicit_family_construction_not_global_literature_optimality",
        predictor="np.encodings.boolean_sizes.predict",
        evidence="BOOLEAN_FAMILY.md; tests/test_boolean_family.py",
    )
