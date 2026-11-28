"""Direct counted maps for linear, quadratic and finite-table constraints."""

from itertools import product, combinations
from np.classic import BinaryILP, signed_bits, _reduction
from np.families.linear import PseudoBoolean, ilp_view
from np.families.quadratic import QUBO
from np.families.csp import FiniteCSP
from np.circuits import CircuitCNF


def sat_linear_data(p):
    rows, rhs = [], []
    for clause in p.clauses:
        row = [0] * p.nvars
        for literal in clause:
            row[abs(literal) - 1] += 1 if literal < 0 else -1
        rows.append(tuple(row))
        rhs.append(sum(x < 0 for x in clause) - 1)
    return tuple(rows), tuple(rhs)


def sat_to_pb(p, *, source_id="sat"):
    rows, rhs = sat_linear_data(p)
    target = PseudoBoolean(
        p.nvars,
        rows,
        ("<=",) * len(rows),
        rhs,
        signed_bits(a for row in rows for a in row),
        signed_bits(rhs),
    )
    return _reduction(
        "sat_to_pb",
        p,
        target,
        source_id,
        "pseudo-boolean-sat",
        tuple,
        tuple,
        source_id=source_id,
    )


def pb_to_ilp(p):
    return _reduction(
        "pb_to_ilp", p, ilp_view(p), "pseudo-boolean-sat", "binary-ilp", tuple, tuple
    )


def ilp_to_pb(p):
    target = PseudoBoolean(
        p.nvars, p.matrix, ("<=",) * len(p.rhs), p.rhs, p.coefficient_bits, p.rhs_bits
    )
    return _reduction(
        "ilp_to_pb", p, target, "binary-ilp", "pseudo-boolean-sat", tuple, tuple
    )


def sat_quadratic_data(p):
    """Sum nonnegative OR and output-pin penalties; no large-M assumption."""
    polynomial = {}
    gates = []

    def add(key, value):
        key = tuple(sorted(set(key)))
        polynomial[key] = polynomial.get(key, 0) + value

    def affine(literal):
        return (
            (((), 1), ((-literal - 1,), -1)) if literal < 0 else (((literal - 1,), 1),)
        )

    def term(a, b=None, coefficient=1):
        for ka, va in affine(a):
            for kb, vb in (((), 1),) if b is None else affine(b):
                add(ka + kb, coefficient * va * vb)

    for clause in p.clauses:
        if not clause:
            add((), 1)
            continue
        value = clause[0]
        for literal in clause[1:-1]:
            z = p.nvars + len(gates) + 1
            # P_OR=a+b+z+ab-2az-2bz, zero iff z=a OR b.
            term(value)
            term(literal)
            term(z)
            term(value, literal)
            term(value, z, -2)
            term(literal, z, -2)
            gates.append((value, literal))
            value = z
        add((), 1)
        term(value, coefficient=-1)
        if len(clause) > 1:
            # No final output variable: the boundary penalty is (1-a)(1-b).
            term(clause[-1], coefficient=-1)
            term(value, clause[-1])
    n = p.nvars + len(gates)
    linear = tuple(polynomial.get((i,), 0) for i in range(n))
    quadratic = tuple(
        (key[0], key[1], a)
        for key, a in sorted(polynomial.items())
        if len(key) == 2 and a
    )
    return n, linear, quadratic, polynomial.get((), 0), tuple(gates)


def sat_to_qubo(p, *, source_id="sat"):
    n, linear, quadratic, constant, gates = sat_quadratic_data(p)
    target = QUBO(
        n,
        linear,
        quadratic,
        constant,
        0,
        signed_bits((*linear, *(a for _, _, a in quadratic))),
        signed_bits((constant,)),
        1,
    )

    def encode(w):
        result = list(w)
        for a, b in gates:
            result.append(
                result[abs(a) - 1] == (a > 0) or result[abs(b) - 1] == (b > 0)
            )
        return tuple(result)

    return _reduction(
        "sat_to_qubo",
        p,
        target,
        source_id,
        "qubo-threshold",
        encode,
        lambda w: w[: p.nvars],
        source_id=source_id,
    )


def qubo_linear_data(p):
    n = p.nvars
    q = len(p.quadratic)
    rows, rhs = [], []
    for j, (a, b, _) in enumerate(p.quadratic):
        z = n + j
        for entries, bound in (
            (((z, 1), (a, -1)), 0),
            (((z, 1), (b, -1)), 0),
            (((a, 1), (b, 1), (z, -1)), 1),
        ):
            row = [0] * (n + q)
            for i, value in entries:
                row[i] += value
            rows.append(tuple(row))
            rhs.append(bound)
    rows.append(p.linear + tuple(a for _, _, a in p.quadratic))
    rhs.append(p.budget - p.constant)
    return tuple(rows), tuple(rhs)


def qubo_to_ilp(p):
    rows, rhs = qubo_linear_data(p)
    target = BinaryILP(
        p.nvars + len(p.quadratic),
        rows,
        rhs,
        signed_bits(a for row in rows for a in row),
        signed_bits(rhs),
    )
    return _reduction(
        "qubo_to_ilp",
        p,
        target,
        "qubo-threshold",
        "binary-ilp",
        lambda w: w + tuple(w[i] and w[j] for i, j, _ in p.quadratic),
        lambda w: w[: p.nvars],
    )


def sat_table_data(p):
    domains = [(0, 1)] * p.nvars
    tables, gates = [], []
    for clause in p.clauses:
        if not clause:
            tables.append(((), ()))
            continue
        value = clause[0]
        for literal in clause[1:-1]:
            z = len(domains)
            domains.append((0, 1))
            scope = tuple(dict.fromkeys((abs(value) - 1, abs(literal) - 1, z)))
            rows = []
            for bits in product((0, 1), repeat=len(scope)):
                assignment = dict(zip(scope, bits))
                result = assignment[abs(value) - 1] == (value > 0) or assignment[
                    abs(literal) - 1
                ] == (literal > 0)
                if assignment[z] == result:
                    rows.append(bits)
            tables.append((scope, tuple(rows)))
            gates.append((value, literal))
            value = z + 1
        last = (value,) if len(clause) == 1 else (value, clause[-1])
        scope = tuple(dict.fromkeys(abs(x) - 1 for x in last))
        rows = tuple(
            bits
            for bits in product((0, 1), repeat=len(scope))
            if any(dict(zip(scope, bits))[abs(x) - 1] == (x > 0) for x in last)
        )
        tables.append((scope, rows))
    return tuple(domains), tuple(tables), tuple(gates)


def sat_to_csp(p, *, source_id="sat"):
    domains, tables, gates = sat_table_data(p)
    target = FiniteCSP(domains, tables)

    def encode(w):
        values = list(map(int, w))
        for a, b in gates:
            values.append(
                int(values[abs(a) - 1] == (a > 0) or values[abs(b) - 1] == (b > 0))
            )
        return tuple(values)

    return _reduction(
        "sat_to_csp",
        p,
        target,
        source_id,
        "finite-csp",
        encode,
        lambda w: tuple(map(bool, w[: p.nvars])),
        source_id=source_id,
    )


def hidden_data(p):
    domains = list(p.domains)
    tables, hidden = [], []
    for scope, rows in p.tables:
        if len(scope) <= 2:
            tables.append((scope, rows))
            continue
        z = len(domains)
        domains.append(tuple(range(len(rows))))
        hidden.append((scope, rows))
        for j, v in enumerate(scope):
            tables.append(
                ((v, z), tuple(sorted((row[j], k) for k, row in enumerate(rows))))
            )
    return tuple(domains), tuple(tables), tuple(hidden)


def csp_to_binary(p):
    domains, tables, hidden = hidden_data(p)
    target = FiniteCSP(domains, tables, "binary-csp")
    return _reduction(
        "csp_to_binary",
        p,
        target,
        "finite-csp",
        "binary-csp",
        lambda w: (
            w + tuple(rows.index(tuple(w[v] for v in scope)) for scope, rows in hidden)
        ),
        lambda w: w[: len(p.domains)],
    )


def binary_to_csp(p):
    return _reduction(
        "binary_to_csp",
        p,
        FiniteCSP(p.domains, p.tables),
        "binary-csp",
        "finite-csp",
        tuple,
        tuple,
    )


def csp_plan(p, backend, *, width_three=False):
    """One-hot domain vectors plus functional row conjunctions."""
    if any(not d for d in p.domains) or any(not rows for _, rows in p.tables):
        c = backend(0, constant=False, width_three=width_three)
        c.clause(())
        return c, lambda w: (), lambda w: ()
    n = sum(map(len, p.domains))
    c = backend(n, constant=False, width_three=width_three)
    blocks = []
    offset = 1
    for domain in p.domains:
        block = tuple(range(offset, offset + len(domain)))
        offset += len(domain)
        blocks.append(block)
        c.clause(block)
        for a, b in combinations(block, 2):
            c.clause((-a, -b))
    for scope, rows in p.tables:
        combinations_count = 1
        for v in scope:
            combinations_count *= len(p.domains[v])
        if len(rows) == combinations_count:
            continue
        support = []
        for row in rows:
            literals = tuple(
                blocks[v][p.domains[v].index(a)] for v, a in zip(scope, row)
            )
            value = literals[0]
            for literal in literals[1:]:
                value = c.and_gate(value, literal)
            support.append(value)
        c.clause(tuple(support))

    def encode(w):
        return tuple(a == value for domain, value in zip(p.domains, w) for a in domain)

    def decode(w):
        return tuple(
            domain[next(j for j, v in enumerate(block) if w[v - 1])]
            for domain, block in zip(p.domains, blocks)
        )

    return c, encode, decode


def csp_to_cnf(p, *, source_id="finite-csp", width_three=False):
    c, encode, decode = csp_plan(p, CircuitCNF, width_three=width_three)
    return _reduction(
        "csp_to_cnf",
        p,
        c.finish(),
        source_id,
        "3sat" if width_three else "sat",
        lambda w: c.evaluate(encode(w)),
        decode,
        source_id=source_id,
        width_three=width_three,
    )
