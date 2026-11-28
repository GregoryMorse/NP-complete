"""Independent exact parameter accounting for the constraint family."""

from itertools import combinations
from np.classic import signed_bits

FUNCTIONS = (
    "sat_to_pb",
    "pb_to_ilp",
    "ilp_to_pb",
    "sat_to_qubo",
    "qubo_to_ilp",
    "sat_to_csp",
    "csp_to_binary",
    "binary_to_csp",
    "csp_to_cnf",
)


def linear_parameters(n, rows, rhs, *, pb=False, relations=(), bits=None):
    a, b = bits or (signed_bits(v for row in rows for v in row), signed_bits(rhs))
    m = len(rhs)
    result = dict(
        n=n,
        m=m,
        nnz=sum(v != 0 for row in rows for v in row),
        b_A=a,
        b_rhs=b,
        integer_payload_bits=n * m * a + m * b,
        representation="dense",
        signed=True,
        witness_bits=n,
    )
    if pb:
        result.update(
            equalities=relations.count("="),
            lower_bounds=relations.count(">="),
            relation_payload_bits=2 * m,
        )
    return result


def qubo_parameters(n, linear, pairs, constant):
    q = len(pairs)
    b = max(1, (n - 1).bit_length())
    a = signed_bits((*linear, *pairs.values()))
    bc = signed_bits((constant,))
    return dict(
        n=n,
        q=q,
        nnz_linear=sum(v != 0 for v in linear),
        b_A=a,
        constant=constant,
        b_constant=bc,
        B=0,
        b_B=1,
        integer_payload_bits=(n + q) * a + bc + 1,
        coordinate_payload_bits=2 * q * b,
        variable_id_bits=b,
        representation="sparse_unordered_pairs",
        witness_bits=n,
    )


def _sat_qubo_statistics(p):
    """Local Boolean finite differences, independent of emitted coefficients."""
    n = p.nvars
    coefficients = {}

    def accumulate(scope, value):
        scope = tuple(sorted(set(scope)))

        def at(selected):
            return value({v: int(v in selected) for v in scope})

        base = at(())
        coefficients[()] = coefficients.get((), 0) + base
        single = {v: at((v,)) for v in scope}
        for v in scope:
            coefficients[v,] = coefficients.get((v,), 0) + single[v] - base
        for a, b in combinations(scope, 2):
            coefficients[a, b] = (
                coefficients.get((a, b), 0) + at((a, b)) - single[a] - single[b] + base
            )

    def truth(x, state):
        return state[abs(x) - 1] if x > 0 else 1 - state[abs(x) - 1]

    for clause in p.clauses:
        if not clause:
            coefficients[()] = coefficients.get((), 0) + 1
            continue
        value = clause[0]
        for literal in clause[1:-1]:
            z = n
            n += 1

            def penalty(state, a=value, b=literal, out=z):
                # Rosenberg AND penalty on complements, not the emitted OR expansion.
                x, y, t = 1 - truth(a, state), 1 - truth(b, state), 1 - state[out]
                return x * y - 2 * x * t - 2 * y * t + 3 * t

            accumulate((abs(value) - 1, abs(literal) - 1, z), penalty)
            value = z + 1
        if len(clause) == 1:
            accumulate((abs(value) - 1,), lambda state, a=value: 1 - truth(a, state))
        else:
            accumulate(
                (abs(value) - 1, abs(clause[-1]) - 1),
                lambda state, a=value, b=clause[-1]: (
                    (1 - truth(a, state)) * (1 - truth(b, state))
                ),
            )
    linear = tuple(coefficients.get((i,), 0) for i in range(n))
    pairs = {
        key: value for key, value in coefficients.items() if len(key) == 2 and value
    }
    return qubo_parameters(n, linear, pairs, coefficients.get((), 0))


def _csp_summary(domains, table_shapes, kind):
    """Shapes are (scope, number of distinct allowed tuples); values explicit."""
    sizes = tuple(map(len, domains))
    bits = tuple(max(1, max(d, default=0).bit_length()) for d in domains)
    n = len(domains)
    vb = max(1, (n - 1).bit_length())
    return dict(
        n=n,
        domain_sizes=sizes,
        D=sum(sizes),
        d_max=max(sizes, default=0),
        c=len(table_shapes),
        r_max=max((len(s) for s, _ in table_shapes), default=0),
        T=sum(q for _, q in table_shapes),
        I=sum(len(s) for s, _ in table_shapes),
        table_entries=sum(len(s) * q for s, q in table_shapes),
        value_bits=bits,
        variable_id_bits=vb,
        domain_payload_bits=sum(d * b for d, b in zip(sizes, bits)),
        table_payload_bits=sum(
            len(s) * vb + q * sum(bits[v] for v in s) for s, q in table_shapes
        ),
        witness_bits=sum(bits),
        kind=kind,
        representation="explicit_positive_tables",
    )


def predict(entry, p):
    fn = entry["function"]
    if fn == "sat_to_pb":
        rows = tuple(
            tuple(clause.count(-i) - clause.count(i) for i in range(1, p.nvars + 1))
            for clause in p.clauses
        )
        rhs = tuple(sum(x < 0 for x in clause) - 1 for clause in p.clauses)
        return linear_parameters(
            p.nvars, rows, rhs, pb=True, relations=("<=",) * len(rows)
        )
    if fn == "pb_to_ilp":
        signs = tuple(
            (row, bound, sign)
            for row, op, bound in zip(p.matrix, p.relations, p.rhs)
            for sign in ((1, -1) if op == "=" else (-1,) if op == ">=" else (1,))
        )
        return linear_parameters(
            p.nvars,
            tuple(tuple(sign * a for a in row) for row, _, sign in signs),
            tuple(sign * b for _, b, sign in signs),
        )
    if fn == "ilp_to_pb":
        return linear_parameters(
            p.nvars,
            p.matrix,
            p.rhs,
            pb=True,
            relations=("<=",) * len(p.rhs),
            bits=(p.coefficient_bits, p.rhs_bits),
        )
    if fn == "sat_to_qubo":
        return _sat_qubo_statistics(p)
    if fn == "qubo_to_ilp":
        q = len(p.quadratic)
        n = p.nvars + q
        values = (*p.linear, *(a for _, _, a in p.quadratic))
        a = signed_bits((*values, -1, 1)) if q else signed_bits(values)
        rhs = (0, 1, p.budget - p.constant) if q else (p.budget - p.constant,)
        b = signed_bits(rhs)
        m = 3 * q + 1
        return dict(
            n=n,
            m=m,
            nnz=8 * q + sum(v != 0 for v in p.linear),
            b_A=a,
            b_rhs=b,
            integer_payload_bits=n * m * a + m * b,
            representation="dense",
            signed=True,
            witness_bits=n,
        )
    if fn == "sat_to_csp":
        n = p.nvars
        shapes = []
        for clause in p.clauses:
            if not clause:
                shapes.append(((), 0))
                continue
            a = clause[0]
            for b in clause[1:-1]:
                scope = tuple(dict.fromkeys((abs(a) - 1, abs(b) - 1, n)))
                shapes.append((scope, 1 << (len(scope) - 1)))
                n += 1
                a = n
            if len(clause) == 1:
                shapes.append(((abs(a) - 1,), 1))
            elif abs(a) == abs(clause[-1]):
                shapes.append(((abs(a) - 1,), 1 if a == clause[-1] else 2))
            else:
                shapes.append(((abs(a) - 1, abs(clause[-1]) - 1), 3))
        return _csp_summary(((0, 1),) * n, shapes, "finite-csp")
    if fn == "csp_to_binary":
        domains = list(p.domains)
        shapes = []
        for scope, rows in p.tables:
            if len(scope) <= 2:
                shapes.append((scope, len(rows)))
            else:
                z = len(domains)
                domains.append(tuple(range(len(rows))))
                shapes.extend(((v, z), len(rows)) for v in scope)
        return _csp_summary(domains, shapes, "binary-csp")
    if fn == "binary_to_csp":
        return {**p.parameters, "kind": "finite-csp"}
    if fn == "csp_to_cnf":
        from .functional import ArithmeticCircuit
        from np.transforms.constraints import csp_plan

        c, _, _ = csp_plan(
            p,
            ArithmeticCircuit,
            width_three=entry.get("options", {}).get("width_three", False),
        )
        return c.parameters
    raise ValueError(fn)


DEFINITIONS = {
    "sat_to_pb": {
        "row": "A[c,i]=negative_occurrences(c,i)-positive_occurrences(c,i); rhs[c]=negative_occurrences(c)-1",
        "sizes": "n unchanged,m unchanged,nnz counts nonzero occurrence differences; exact minimal signed coefficient/RHS widths; all rows <=",
    },
    "pb_to_ilp": {
        "sizes": "n unchanged,m_out=m+number of equalities; >= negates row and RHS; = emits both signs",
        "bits": "minimal signed widths of actual emitted values, including negation overflow; dense payload n*m_out*b_A+m_out*b_rhs",
    },
    "ilp_to_pb": {
        "sizes": "same matrix, RHS, declared widths and witness bits; m <= tags cost 2m bits"
    },
    "sat_to_qubo": {
        "G": "sum max(clause_width-2,0); n_out=n+G; final clause gate is eliminated",
        "polynomial": "sum prefix P_OR(a,b,z) plus (1-a)(1-b) on each final binary boundary; unit clause costs 1-a; empty clause costs 1; budget=0",
        "P_OR": "a+b+z+ab-2az-2bz; substitute signed literals as x or 1-x, fold x^2=x and aggregate coefficients",
        "exact_coefficients": "for each local penalty f: c=f(0), a_i=f(e_i)-f(0), q_ij=f(e_i+e_j)-f(e_i)-f(e_j)+f(0); sum local contributions and delete zero pairs",
        "payload": "q=#nonzero unordered pairs after aggregation; integer bits=(n_out+q)*b_A+b_constant+1; coordinate bits=2q*max(1,bit_length(n_out-1)); widths are minimal signed widths",
    },
    "qubo_to_ilp": {
        "sizes": "q nonzero quadratic pairs: n_out=n+q,m_out=3q+1,nnz_out=8q+nnz_linear",
        "rows": "for each z=x_i*x_j: z-x_i<=0,z-x_j<=0,x_i+x_j-z<=1; objective row <=B-constant",
        "bits": "minimal signed widths among actual objective/gadget coefficients and RHS; product gates have unique values",
    },
    "sat_to_csp": {
        "sizes": "G=sum max(width-2,0); n_out=n+G, all domains {0,1}; c=m+G",
        "tables": "prefix OR: r distinct input/output IDs and 2^(r-1) rows; final clause table has arity<=2, three rows on distinct variables, one on repeated same-sign variable, two on an opposite-literal tautology; unit has one row; empty clause is empty zero-arity table",
        "payload": "I=sum r,T=sum allowed rows,entries=sum(r*rows),domain bits=2*n_out,table bits=I*variable_id_bits+entries",
    },
    "csp_to_binary": {
        "h": "number of source tables with arity>2",
        "sizes": "n_out=n+h; keep lower-arity tables; each replaced r-ary table with q rows adds one explicit q-value domain and r binary tables each with q pairs",
        "payload": "each binary link to original v uses q*(value_bits[v]+max(1,bit_length(q-1))) value bits plus two variable IDs; original variables, including unused ones, retained",
    },
    "binary_to_csp": {
        "sizes": "unchanged domains, tables and parameters except explicit relation kind"
    },
    "csp_to_cnf": {
        "constant_false": "empty domain or empty table: n_out=0,m_out=1,k=L=0",
        "one_hot": "D=sum d_i original bits; n at-least-one clauses and sum binom(d_i,2) exclusions",
        "tables": "skip complete tables; A=sum q*max(r-1,0) on remaining tables; each allowed row is a functional conjunction, and its table adds one clause of width q",
        "unrestricted_sizes": "n_out=D+A,m_out=n+sum binom(d_i,2)+3A+c_active,L=D+2*sum binom(d_i,2)+7A+sum q_active",
        "width_three": "S=sum max(width-3,0) over domain at-least-one and active table clauses; add S variables,3S clauses,6S literals; maximum width capped at 3",
        "accounting": "independent gate-count backend executes the same explicit clause/gate schedule, without constructing CNF",
    },
}


def environment(entry, p):
    return {"OUT_" + k: v for k, v in predict(entry, p).items()}


def spec(entry):
    # Parameters are listed explicitly by target family, never measured from an emitted instance.
    target = entry["target"]
    if target in ("sat", "3sat"):
        keys = ("n", "m", "k", "k_bound", "L", "variable_id_bits", "witness_bits")
    elif target in ("binary-ilp", "pseudo-boolean-sat"):
        keys = (
            "n",
            "m",
            "nnz",
            "b_A",
            "b_rhs",
            "integer_payload_bits",
            "representation",
            "signed",
            "witness_bits",
        )
        if target == "pseudo-boolean-sat":
            keys += ("equalities", "lower_bounds", "relation_payload_bits")
    elif target == "qubo-threshold":
        keys = (
            "n",
            "q",
            "nnz_linear",
            "b_A",
            "constant",
            "b_constant",
            "B",
            "b_B",
            "integer_payload_bits",
            "coordinate_payload_bits",
            "variable_id_bits",
            "representation",
            "witness_bits",
        )
    else:
        keys = (
            "n",
            "domain_sizes",
            "D",
            "d_max",
            "c",
            "r_max",
            "T",
            "I",
            "table_entries",
            "value_bits",
            "variable_id_bits",
            "domain_payload_bits",
            "table_payload_bits",
            "witness_bits",
            "kind",
            "representation",
        )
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
        fiber_per_source_witness="1",
        optimality_status="explicit_family_baseline_not_global_optimality",
        predictor="np.encodings.constraint_sizes.predict",
        evidence="CONSTRAINT_FAMILY.md; tests/test_constraint_family.py",
    )
