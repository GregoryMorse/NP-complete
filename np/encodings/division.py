"""Exact division of a fixed unsigned integer with bounded prefix remainders."""

from .cell_inputs import validate
from .logic import Logic


def _equal(logic, first, second):
    logic.clause((-first, second))
    logic.clause((first, -second))


def constrain_exact_division(circuit, number, divisor, quotient):
    """Constrain divisor * quotient = number using low-to-high operand wires."""
    divisor, quotient = tuple(divisor), tuple(quotient)
    width = len(divisor)
    if not divisor or not quotient or not 0 <= number < 1 << (width + len(quotient)):
        raise ValueError("exact division requires nonempty words and a fitting dividend")
    validate(circuit, divisor + quotient)
    logic = Logic(circuit)
    digits = tuple(logic.true if number >> i & 1 else logic.false for i in range(width + len(quotient)))
    remainder = digits[len(quotient):]
    for i in range(len(quotient) - 1, 0, -1):
        shifted = (digits[i], *remainder[:-1])
        carry = logic.true
        difference = []
        for bit, d in zip(shifted, divisor, strict=True):
            term = logic.and_(quotient[i], d)
            low, carry = circuit.full_adder(bit, -term, carry)
            difference.append(low)
        # The incoming high bit must cancel the borrow from the low word.
        _equal(logic, remainder[-1], -carry)
        remainder = tuple(difference)
    # The last remainder is zero, so this row needs only wire equalities.
    selected = tuple(logic.and_(quotient[0], d) for d in divisor)
    for bit, term in zip((digits[0], *remainder), (*selected, logic.false), strict=True):
        _equal(logic, bit, term)
