"""Joint half-adder CNF with unique sum/carry outputs and exact raw costs."""
from .cell_inputs import validate


def emit(circuit, left, right):
    validate(circuit, (left, right))
    sum_bit = circuit.fresh()
    carry_bit = circuit.fresh()
    circuit.gates.extend(((sum_bit, 'xor', (left, right)),
                          (carry_bit, 'and', (left, right))))
    for row in ((right, -carry_bit), (-sum_bit, -carry_bit),
                (-left, right, sum_bit), (left, -right, sum_bit),
                (left, right, -sum_bit), (-left, -right, carry_bit)):
        circuit.clause(row)
    return sum_bit, carry_bit
