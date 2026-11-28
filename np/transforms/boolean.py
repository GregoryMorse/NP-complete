"""Counted direct constructions among Boolean constraint families."""

from itertools import combinations
from dataclasses import replace
from np.classic import _reduction
from np.model import CNF
from np.reductions import Reduction
from np.circuits import CircuitCNF
from np.families.boolean import TripleFormula, CircuitSAT, zero_certificate
from np.families.boolean_gadgets import exact_one_or, exact_one_or_values, nae_or


def triple_to_cnf(p, *, width_three=False):
    certificate = zero_certificate(p)
    if certificate:
        out = CNF(0, ((),))
        result = _reduction(
            "triple_to_cnf",
            p,
            out,
            p.kind,
            "3sat" if width_three else "sat",
            tuple,
            tuple,
            width_three=width_three,
        )
        return replace(
            result, metadata=result.metadata | dict(zero_certificate=certificate)
        )
    clauses = []
    for c in p.clauses:
        clauses.append(c)
        if p.exact_one:
            clauses.extend(tuple(-x for x in pair) for pair in combinations(c, 2))
        else:
            clauses.append(tuple(-x for x in c))
    if p.normalized and p.nvars:
        clauses.append((-1,))
    out = CNF(p.nvars, tuple(clauses))
    return _reduction(
        "triple_to_cnf",
        p,
        out,
        p.kind,
        "3sat" if width_three else "sat",
        tuple,
        tuple,
        width_three=width_three,
    )


def sat_to_exact_one(p, *, source_id="sat"):
    if any(not c for c in p.clauses):
        out = TripleFormula(1, ((1, 1, 1),))
        encode = lambda w: ()
    elif not p.clauses:
        out = TripleFormula(p.nvars, ())
        encode = tuple
    else:
        false, true = p.nvars + 1, p.nvars + 2
        clauses = [(false, false, true)]
        next_var = true + 1
        gates = []
        for c in p.clauses:
            a = c[0]
            for b in c[1:]:
                z, u, v, w = range(next_var, next_var + 4)
                next_var += 4
                clauses.extend(exact_one_or(a, b, z, u, v, w))
                gates.append((a, b))
                a = z
            clauses.append((a, false, false))
        out = TripleFormula(next_var - 1, tuple(clauses))

        def encode(w):
            values = list(w) + [False, True]
            for a, b in gates:
                x = values[abs(a) - 1] == (a > 0)
                y = values[abs(b) - 1] == (b > 0)
                values.extend(exact_one_or_values(x, y))
            return tuple(values)

    return _reduction(
        "sat_to_exact_one",
        p,
        out,
        source_id,
        "1-in-3sat",
        encode,
        lambda w: w[: p.nvars],
        source_id=source_id,
    )


def exact_one_positive(p):
    if p.kind != "1-in-3sat":
        raise ValueError("signed exact-one source required")
    negatives = sorted({-x for c in p.clauses for x in c if x < 0})
    if not negatives:
        out = TripleFormula(p.nvars, p.clauses, "positive-1-in-3sat")
        encode = tuple
    else:
        wires = {x: p.nvars + 1 + i for i, x in enumerate(negatives)}
        false = p.nvars + len(negatives) + 1
        true = false + 1
        clauses = [(false, false, true)] + [(x, wires[x], false) for x in negatives]
        clauses.extend(tuple(x if x > 0 else wires[-x] for x in c) for c in p.clauses)
        out = TripleFormula(true, tuple(clauses), "positive-1-in-3sat")
        encode = lambda w: (
            tuple(w) + tuple(not w[x - 1] for x in negatives) + (False, True)
        )
    return _reduction(
        "exact_one_positive", p, out, p.kind, out.kind, encode, lambda w: w[: p.nvars]
    )


def triple_inclusion(p, *, target_id):
    allowed = {
        "positive-1-in-3sat": "1-in-3sat",
        "positive-nae-3sat": "nae-3sat",
        "normalized-positive-nae-3sat": "normalized-nae-3sat",
    }
    if allowed.get(p.kind) != target_id:
        raise ValueError("incompatible triple inclusion")
    out = TripleFormula(p.nvars, p.clauses, target_id)
    return _reduction(
        "triple_inclusion", p, out, p.kind, target_id, tuple, tuple, target_id=target_id
    )


def sat_to_nae(p, *, source_id="sat", normalized=True):
    kind = "normalized-nae-3sat" if normalized else "nae-3sat"
    if any(not c for c in p.clauses):
        out = TripleFormula(1, ((1, 1, 1),), kind)
        build = lambda w: ()
    else:
        clauses = []
        gates = []
        next_var = p.nvars + 2
        false = 1

        def shifted(x):
            return x + 1 if x > 0 else x - 1

        for c in p.clauses:
            a = shifted(c[0])
            for literal in c[1:]:
                b = shifted(literal)
                z = next_var
                next_var += 1
                clauses.extend(nae_or(a, b, z, false))
                gates.append((a, b))
                a = z
            clauses.append((a, false, false))
        out = TripleFormula(next_var - 1, tuple(clauses), kind)

        def build(w):
            values = [False] + list(w)
            for a, b in gates:
                values.append(
                    values[abs(a) - 1] == (a > 0) or values[abs(b) - 1] == (b > 0)
                )
            return tuple(values)

    def decode(w):
        return tuple(w[i + 1] != w[0] for i in range(p.nvars))

    if normalized:
        return _reduction(
            "sat_to_nae",
            p,
            out,
            source_id,
            kind,
            build,
            decode,
            source_id=source_id,
            normalized=True,
        )
    # With a nonempty reference bit, global complement gives exactly two lifts.
    from np.lab import relation_ids

    if source_id not in relation_ids(p):
        raise ValueError("SAT source convention mismatch")

    def encode_checked(w):
        if not p.accepts(w):
            raise ValueError("invalid source assignment")
        return build(w)

    def decode_checked(w):
        if not out.accepts(w):
            raise ValueError("invalid target assignment")
        result = decode(w)
        if not p.accepts(result):
            raise AssertionError("invalid decoded assignment")
        return result

    entry = dict(
        id="sat_to_nae",
        source=source_id,
        target=kind,
        function="sat_to_nae",
        options=dict(source_id=source_id, normalized=False),
        counting="constant_factor",
    )
    return Reduction(
        "sat_to_nae",
        source_id,
        kind,
        p,
        out,
        "constant_factor",
        out.size,
        decode_checked,
        encode_checked,
        dict(
            classic_entry=entry,
            count_factor=2,
            fiber_law="one assignment for each value of the global reference bit",
        ),
    )


def nae_positive_shape(p):
    clean = tuple(c for c in p.clauses if not any(-x in c for x in c))
    impossible = any(len(set(c)) == 1 for c in clean)
    negatives = tuple(sorted({-x for c in clean for x in c if x < 0}))
    binary = sum(len(set(c)) == 2 for c in clean)
    return clean, impossible, negatives, binary


def nae_positive(p):
    if p.kind not in ("nae-3sat", "normalized-nae-3sat"):
        raise ValueError("signed NAE source required")
    kind = "normalized-positive-nae-3sat" if p.normalized else "positive-nae-3sat"
    clean, impossible, negatives, binary = nae_positive_shape(p)
    if impossible:
        out = TripleFormula(5, tuple(combinations(range(1, 6), 3)), kind)
        encode = lambda w: ()
    elif not negatives and not binary:
        out = TripleFormula(p.nvars, clean, kind)
        encode = tuple
    else:
        # The first source variable fixes the phase of the unique 2-color block.
        # F1,F2 have one color, T1,T2,T3 the other: nine positive hyperedges.
        wires = {x: p.nvars + 1 + i for i, x in enumerate(negatives)}
        f1 = 1
        f2 = p.nvars + len(negatives) + 1
        t1, t2, t3 = range(f2 + 1, f2 + 4)
        anchor = (f1, f2, t1, t2, t3)
        clauses = [c for c in combinations(anchor, 3) if c != (t1, t2, t3)]
        for x in negatives:
            clauses.extend(((x, wires[x], f2), (x, wires[x], t1)))
        for c in clean:
            c = tuple(x if x > 0 else wires[-x] for x in c)
            unique = tuple(sorted(set(c)))
            if len(unique) == 2:
                a, b = unique
                clauses.extend(((a, b, f2), (a, b, t1)))
            else:
                clauses.append(c)
        out = TripleFormula(t3, tuple(clauses), kind)

        def encode(w):
            return (
                tuple(w)
                + tuple(not w[x - 1] for x in negatives)
                + (w[0], not w[0], not w[0], not w[0])
            )

    return _reduction(
        "nae_positive", p, out, p.kind, kind, encode, lambda w: w[: p.nvars]
    )


def sat_to_circuit(p, *, source_id="sat"):
    if any(not c for c in p.clauses):
        out = CircuitSAT(0, (), False)
    elif not p.clauses:
        out = CircuitSAT(p.nvars, (), True)
    else:
        gates = []
        negative = {}
        for v in sorted({-x for c in p.clauses for x in c if x < 0}):
            negative[v] = p.nvars + len(gates)
            gates.append(("not", (v - 1,)))
        outputs = []
        for c in p.clauses:
            inputs = tuple(x - 1 if x > 0 else negative[-x] for x in c)
            if len(c) == 1:
                outputs.append(inputs[0])
            else:
                outputs.append(p.nvars + len(gates))
                gates.append(("or", inputs))
        if len(outputs) == 1:
            output = outputs[0]
        else:
            output = p.nvars + len(gates)
            gates.append(("and", tuple(outputs)))
        out = CircuitSAT(p.nvars, tuple(gates), output)
    return _reduction(
        "sat_to_circuit",
        p,
        out,
        source_id,
        "circuit-sat",
        tuple,
        tuple,
        source_id=source_id,
    )


def circuit_plan(p, backend, *, width_three=False):
    if type(p.output) is bool:
        c = backend(p.ninputs if p.output else 0, constant=False)
        if not p.output:
            c.clause(())
        return c
    reachable = set()
    stack = [p.output]
    while stack:
        node = stack.pop()
        if node in reachable:
            continue
        reachable.add(node)
        if node >= p.ninputs:
            stack.extend(p.gates[node - p.ninputs][1])
    needed = [(i, gate) for i, gate in enumerate(p.gates, p.ninputs) if i in reachable]
    constants = any(
        op in ("false", "true") or op in ("and", "or") and not args
        for _, (op, args) in needed
    )
    c = backend(p.ninputs, width_three=width_three, constant=constants)
    wires = list(range(1, p.ninputs + 1))
    for i, (op, args) in enumerate(p.gates, p.ninputs):
        if i not in reachable:
            wires.append(None)
            continue
        a = tuple(wires[v] for v in args)
        if op == "false":
            wire = c.false
        elif op == "true":
            wire = -c.false
        elif op == "not":
            wire = -a[0]
        elif op == "xor":
            wire = c.xor_gate(*a)
        elif len(a) == 1:
            wire = a[0]
        elif op == "or":
            wire = c.or_gate(a)
        elif not a:
            wire = -c.false
        else:
            wire = a[0]
            for b in a[1:]:
                wire = c.and_gate(wire, b)
        wires.append(wire)
    c.clause((wires[p.output],))
    return c


def circuit_to_cnf(p, *, width_three=False):
    c = circuit_plan(p, CircuitCNF, width_three=width_three)
    out = c.finish()
    return _reduction(
        "circuit_to_cnf",
        p,
        out,
        "circuit-sat",
        "3sat" if width_three else "sat",
        c.evaluate,
        lambda w: w[: p.ninputs],
        width_three=width_three,
    )
