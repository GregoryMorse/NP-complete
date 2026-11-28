"""Joint width-three full-adder cell; all three fresh outputs are functional."""


def emit(circuit,left,right,carry):
    from .cell_inputs import validate
    validate(circuit,(left,right,carry))
    parity=circuit.fresh();sum_bit=circuit.fresh();carry_bit=circuit.fresh()
    circuit.gates.extend(((parity,'xor',(right,carry)),(sum_bit,'xor',(left,parity)),
        (carry_bit,'majority',(left,right,carry))))
    for row in ((left,-sum_bit,parity),(-left,sum_bit,parity),
        (right,carry,-parity),(-right,-carry,-parity),(-right,carry,parity),
        (-carry,carry_bit,parity),(right,-carry_bit,parity),(left,sum_bit,-parity),
        (-left,carry_bit,-parity),(-sum_bit,-carry_bit,-parity)):
        circuit.clause(row)
    return sum_bit,carry_bit
