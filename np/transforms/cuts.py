"""Direct cuts constructions with explicit witness contracts."""

from math import gcd
from np.classic import _reduction, _ilp
from np.graphs import Graph
from np.families.models import MaxCut


def cut_to_ilp(p):
    n = p.graph.nvertices
    e = len(p.graph.edges)
    rows = []
    rhs = []
    for j, (a, b) in enumerate(p.graph.edges):
        z = n + j
        for terms, bound in (
            (((a, 1), (b, -1), (z, -1)), 0),
            (((b, 1), (a, -1), (z, -1)), 0),
            (((z, 1), (a, -1), (b, -1)), 0),
            (((z, 1), (a, 1), (b, 1)), 2),
        ):
            row = [0] * (n + e)
            for v, c in terms:
                row[v] += c
            rows.append(row)
            rhs.append(bound)
    if n:
        row = [0] * (n + e)
        row[0] = 1
        rows.append(row)
        rhs.append(0)
    rows.append([0] * n + [-1] * e)
    rhs.append(-p.threshold)
    out = _ilp(n + e, rows, rhs)
    return _reduction(
        "cut_to_ilp",
        p,
        out,
        "max-cut",
        "binary-ilp",
        lambda w: w + tuple(w[a] != w[b] for a, b in p.graph.edges),
        lambda w: w[:n],
    )


def cut_recipe(p):
    """Nonnegative functional OR penalties, then signed cut coefficients.

    Recipe arithmetic is separate from graph emission; coefficients are in
    binary and divided by a common gcd before any unit-edge replication.
    """
    if any(not cl for cl in p.clauses):
        return dict(case="false", variables=0)
    if all(len(cl) == 1 for cl in p.clauses):
        units = set(cl[0] for cl in p.clauses)
        if any(-x in units for x in units):
            return dict(case="false", variables=0)
        return dict(
            case="units",
            variables=p.nvars,
            positive=sorted(x for x in units if x > 0),
            negative=sorted(-x for x in units if x < 0),
        )
    polynomial = {}
    gates = []
    variables = p.nvars

    def add(key, value):
        polynomial[key] = polynomial.get(key, 0) + value
        if not polynomial[key]:
            del polynomial[key]

    def affine(lit):
        return {(): int(lit < 0), (abs(lit),): 1 if lit > 0 else -1}

    def add_affine(a, scale):
        for key, value in a.items():
            add(key, scale * value)

    def multiply(a, b, scale):
        for ka, va in a.items():
            for kb, vb in b.items():
                add(tuple(sorted(set(ka + kb))), scale * va * vb)

    def complement(lit):
        return affine(-lit)

    for clause in p.clauses:
        a = clause[0]
        for b in clause[1:]:
            variables += 1
            z = variables
            gates.append((a, b, z))
            # AND penalty on (not a,not b,not z), zero iff z=a OR b.
            x, y, t = complement(a), complement(b), complement(z)
            multiply(x, y, 1)
            multiply(x, t, -2)
            multiply(y, t, -2)
            add_affine(t, 3)
            a = z
        add_affine(complement(a), 1)
    constant = polynomial.get((), 0)
    linear = {i: polynomial.get((i,), 0) for i in range(1, variables + 1)}
    coeff = {}
    for key, value in polynomial.items():
        if len(key) == 2:
            a, b = key
            coeff[a, b] = value
    for i in range(1, variables + 1):
        amount = -2 * linear[i] - sum(
            value for edge, value in coeff.items() if i in edge
        )
        if amount:
            coeff[0, i] = amount
    common = 0
    for a in tuple(coeff.values()) + (2 * constant,):
        common = gcd(common, abs(a))
    common = max(common, 1)
    coeff = {edge: a // common for edge, a in coeff.items()}
    threshold = 2 * constant // common
    positive = sum(a for a in coeff.values() if a > 0)
    negative = sum(-a for a in coeff.values() if a < 0)
    # Positive unit coefficients need no clone. Remaining coefficients use
    # individually indexed signed clones with unique hard-wire extensions.
    clones_positive = sum(a for a in coeff.values() if a > 1)
    clones_negative = negative
    direct = sum(a == 1 for a in coeff.values())
    soft = positive + negative
    priority = soft + 1
    hard = priority * (2 * clones_positive + 3 * clones_negative)
    return dict(
        case="general",
        variables=variables,
        gates=gates,
        coeff=coeff,
        constant=constant,
        gcd=common,
        positive=positive,
        negative=negative,
        clones_positive=clones_positive,
        clones_negative=clones_negative,
        direct=direct,
        priority=priority,
        hard=hard,
        threshold=hard + threshold + negative,
    )


def sat_to_cut(p, *, source_id="sat"):
    recipe = cut_recipe(p)
    case = recipe["case"]
    edges = []
    clones = []
    if case == "false":
        out = MaxCut(Graph(0, (), False), 1)
        build = lambda w: ()
    elif case == "units":
        edges.extend((0, i) for i in recipe["positive"])
        next_v = p.nvars + 1
        for i in recipe["negative"]:
            edges.extend(((0, next_v), (next_v, i)))
            next_v += 1
        out = MaxCut(Graph(next_v, tuple(edges), False), len(edges))
        build = lambda w: (False,) + tuple(w) + (True,) * len(recipe["negative"])
    else:
        next_v = 1 + recipe["variables"]
        priority = recipe["priority"]
        for (a, b), amount in sorted(recipe["coeff"].items()):
            if amount == 1:
                edges.append((a, b))
                continue
            for _ in range(abs(amount)):
                clone = next_v
                next_v += 1
                edges.append((a, clone))
                wire = []
                for _ in range(priority):
                    if amount > 0:
                        middle = next_v
                        next_v += 1
                        edges.extend(((b, middle), (middle, clone)))
                        wire.append((middle,))
                    else:
                        u, v = next_v, next_v + 1
                        next_v += 2
                        edges.extend(((b, u), (u, v), (v, clone)))
                        wire.append((u, v))
                clones.append((b, amount < 0, clone, wire))
        out = MaxCut(Graph(next_v, tuple(edges), False), recipe["threshold"])

        def build(w):
            values = [False] + list(w)
            for a, b, z in recipe["gates"]:
                assert z == len(values)
                values.append(
                    (values[abs(a)] == (a > 0)) or (values[abs(b)] == (b > 0))
                )
            for b, neg, clone, wire in clones:
                assert clone == len(values)
                values.append(values[b] != neg)
                for vertices in wire:
                    values.append(not values[b])
                    if len(vertices) == 2:
                        values.append(values[b])
            return tuple(values)

    return _reduction(
        "sat_to_cut",
        p,
        out,
        source_id,
        "max-cut",
        build,
        lambda w: w[1 : 1 + p.nvars],
        source_id=source_id,
    )
