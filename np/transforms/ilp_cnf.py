"""Direct clausal rows with a shared functional arithmetic fallback."""
from ..classic import _reduction
from ..circuits import CircuitCNF
from ..model import CNF
from ..encodings.weighted_rows import blocks
from ..encodings.weighted_words import emit as weighted_sum


def build(p, *, width_three=False, encoding='clausal', target_id=None):
    if type(width_three) is not bool:
        raise ValueError('Boolean width-three flag required')
    if target_id is not None and (type(target_id) is not str or target_id not in ('sat', '3sat')):
        raise ValueError('SAT or 3SAT destination required')
    if target_id == '3sat' and not width_three:
        raise ValueError('3SAT destination requires width-three emission')
    destination = ('3sat' if width_three else 'sat') if target_id is None else target_id
    rows = blocks(p, encoding)
    if rows is None:
        return _reduction('ilp_to_cnf', p, CNF(0, ((),)), 'binary-ilp', destination,
                          lambda _: (), lambda _: (), width_three=width_three, encoding=encoding, target_id=target_id)
    circuit = CircuitCNF(p.nvars, width_three=width_three,
                         constant=any(row.clause is None for row in rows))
    for row in rows:
        if row.clause is not None:
            circuit.clause(row.clause)
            continue
        if encoding == 'clausal':
            word = weighted_sum(circuit, row.terms, row.width, addition='modular')
        else:
            word = (circuit.false,)*row.width
            for literal, coefficient in row.terms:
                addend = tuple(literal if coefficient & (1 << i) else circuit.false
                               for i in range(row.width))
                word = circuit.add_words(word, addend)
        circuit.at_most_constant(word, row.bound)
    return _reduction('ilp_to_cnf', p, circuit.finish(), 'binary-ilp', destination,
                      circuit.evaluate, lambda w: w[:p.nvars],
                      width_three=width_three, encoding=encoding, target_id=target_id)
