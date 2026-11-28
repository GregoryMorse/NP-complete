"""Functional low-word addition with specialized first and final cells."""
from .cell_inputs import validate


def emit(circuit, left, right):
    left, right = tuple(left), tuple(right)
    if len(left) != len(right):
        raise ValueError('equal word widths required')
    validate(circuit, left+right)
    if not left:
        return ()
    if len(left) == 1:
        return (circuit.xor_gate(left[0], right[0]),)
    bit, carry = circuit.half_adder(left[0], right[0])
    result = [bit]
    for a, b in zip(left[1:-1], right[1:-1]):
        bit, carry = circuit.full_adder(a, b, carry)
        result.append(bit)
    result.append(circuit.sum_bit(left[-1], right[-1], carry))
    return tuple(result)
