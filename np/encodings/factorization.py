"""Exact-width unsigned factorization with optional low-residue constraints."""

from math import gcd

from np.circuits import CircuitCNF
from np.factorization_carries import carry_units
from np.factorization_frontier import prefix_units, viable_prefixes
from np.factorization_joins import factor_join_deductions
from np.factorization_windows import additional_window_clauses, factor_window_deductions

from .division import constrain_exact_division
from .multiplication import emit_product


def low_product_clauses(number, left, right):
    """Constrain equally sized low words to multiply to number modulo 2**width."""
    left, right = tuple(left), tuple(right)
    if len(left) != len(right):
        raise ValueError("low words need equal widths")
    modulus = 1 << len(left)
    fixed_low = int(bool(left) and bool(number & 1))
    if fixed_low:
        yield (left[0],)
        yield (right[0],)
    for a in range(fixed_low, modulus, 1 + fixed_low):
        guard = tuple(-bit if a >> i & 1 else bit for i, bit in enumerate(left[fixed_low:], fixed_low))
        divisor = gcd(a, modulus)
        if number % divisor:
            yield guard
            continue
        reduced = modulus // divisor
        if reduced == 1:
            continue
        b = (number // divisor) * pow(a // divisor, -1, reduced) % reduced
        for i in range(fixed_low, reduced.bit_length() - 1):
            yield (*guard, right[i] if b >> i & 1 else -right[i])


def factorization_cnf(number, left_width, right_width, *, encoding="schoolbook", residue_bits=0,
                      frontier_bits=0, carry_filter=False, carry_probes=0, window_columns=0,
                      window_only_stricter=False, join_columns=0, join_assumptions=()):
    """Return the CNF and the two original operand wires in low-to-high order."""
    if left_width <= 0 or right_width <= 0:
        raise ValueError("factor widths must be positive")
    if not 0 <= number < 1 << (left_width + right_width):
        raise ValueError("product does not fit the declared output width")
    if not 0 <= residue_bits <= min(left_width, right_width, 8):
        raise ValueError("residue bits must fit both operands and be at most eight")
    if carry_probes < 0 or (carry_filter and not frontier_bits):
        raise ValueError("carry probing needs a nonnegative budget and filtering needs a frontier")
    if window_only_stricter and not window_columns:
        raise ValueError("window selection needs a nonzero window width")
    if join_assumptions and not join_columns:
        raise ValueError("join assumptions need a nonzero join width")
    circuit = CircuitCNF(left_width + right_width)
    left = tuple(range(1, left_width + 1))
    right = tuple(range(left_width + 1, left_width + right_width + 1))
    frontier_units = ()
    if frontier_bits:
        radix, states = viable_prefixes(number, left_width, right_width, frontier_bits,
                                        carry_filter=carry_filter)
        frontier_units = prefix_units(radix, states, left[:frontier_bits], right[:frontier_bits])
    inferred = carry_units(number, left, right, max_probes=carry_probes) if carry_probes else ()
    window_clauses = ()
    if window_columns:
        window_clauses = factor_window_deductions(number, left_width, right_width,
                                                  columns=window_columns).clauses
        if window_only_stricter:
            window_clauses = additional_window_clauses(number, (left_width, right_width), window_clauses)
    joins = (factor_join_deductions(number, left_width, right_width, columns=join_columns,
                                   assumptions=join_assumptions).clauses if join_columns else ())
    if encoding == "division":
        true = -circuit.false
        divisor = [*left[:-1], true]
        quotient = [*right[:-1], true]
        if number & 1:
            divisor[0] = quotient[0] = true
            circuit.clause((left[0],))
            circuit.clause((right[0],))
        constrain_exact_division(circuit, number, divisor, quotient)
    else:
        out = emit_product(circuit, left, right, encoding=encoding)
        for i, wire in enumerate(out):
            circuit.clause((wire if number >> i & 1 else -wire,))
    circuit.clause((left[-1],))
    circuit.clause((right[-1],))
    if residue_bits:
        for clause in low_product_clauses(number, left[:residue_bits], right[:residue_bits]):
            circuit.clause(clause)
    for clause in dict.fromkeys(frontier_units + inferred + window_clauses + joins):
        circuit.clause(clause)
    return circuit.finish(), left, right
