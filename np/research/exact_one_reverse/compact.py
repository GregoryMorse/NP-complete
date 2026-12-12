"""Anchor-free signed exact-one compiler with a one-triple binary terminal."""

from np.encodings.boolean_sizes import triple_parameters
from np.families.boolean import TripleFormula
from np.families.boolean_gadgets import exact_one_or, exact_one_or_values
from np.lab import relation_ids
from np.reductions import Reduction


TARGET = "1-in-3sat"


def compact_parameters(source):
    if any(not row for row in source.clauses):
        return triple_parameters(1, 1, TARGET)
    gates = sum(max(0, len(row) - 2) for row in source.clauses)
    terminals = sum(len(row) >= 2 for row in source.clauses)
    return triple_parameters(source.nvars + 4 * gates + terminals,
                             len(source.clauses) + 3 * gates, TARGET)


def compact_negative_variables(source):
    """Count distinct negative labels before a signed-to-positive conversion."""
    if any(not row for row in source.clauses):
        return 0
    labels = set()
    gates = 0
    for row in source.clauses:
        if len(row) == 1:
            labels.add(abs(row[0]))
        elif len(row) == 2:
            labels.update(lit for lit in row if lit > 0)
        else:
            gates += len(row) - 2
            labels.update(-lit for lit in row[:-1] if lit < 0)
            if row[-1] > 0:
                labels.add(row[-1])
    return gates + len(labels)


def compact_sat_to_exact_one(source, *, source_id="sat"):
    if source_id not in ("sat", "3sat") or source_id not in relation_ids(source):
        raise ValueError("the constructor requires the specified SAT source relation")
    if any(not row for row in source.clauses):
        target = TripleFormula(1, ((1, 1, 1),))
        plan = []
    else:
        clauses, plan = [], []
        next_var = source.nvars + 1
        for row in source.clauses:
            left = row[0]
            for right in row[1:-1]:
                clauses.extend(exact_one_or(left, right, *range(next_var, next_var + 4)))
                plan.append((left, right, False))
                left = next_var
                next_var += 4
            if len(row) == 1:
                clauses.append((left, -left, -left))
            else:
                right = row[-1]
                clauses.append((-left, -right, next_var))
                plan.append((left, right, True))
                next_var += 1
        target = TripleFormula(next_var - 1, tuple(clauses))
    assert compact_parameters(source) == target.parameters

    def encode(word):
        if not source.accepts(word):
            raise ValueError("invalid source witness")
        values = list(word)
        for left, right, terminal in plan:
            a = values[abs(left) - 1] == (left > 0)
            b = values[abs(right) - 1] == (right > 0)
            if terminal:
                values.append(a and b)
            else:
                values.extend(exact_one_or_values(a, b))
        result = tuple(values)
        if not target.accepts(result):
            raise AssertionError("invalid encoded witness")
        return result

    def decode(word):
        if not target.accepts(word):
            raise ValueError("invalid target witness")
        result = tuple(word[:source.nvars])
        if encode(result) != word:
            raise AssertionError("target auxiliary assignment is not unique")
        return result

    return Reduction("compact_sat_to_exact_one", source_id, TARGET, source, target,
                     "bijective", target.size, decode, encode)
