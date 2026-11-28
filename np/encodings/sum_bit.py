"""Functional three-input parity with two XOR cells and no outgoing carry."""
from .cell_inputs import validate


def emit(circuit, left, right, carry):
    validate(circuit, (left, right, carry))
    parity = circuit.xor_gate(left, right)
    return circuit.xor_gate(parity, carry)
