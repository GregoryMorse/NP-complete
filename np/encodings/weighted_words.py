"""Functional modular sums, seeded by the first coefficient-masked literal.

Remaining additions use full-adder cells by default, or the specialized modular
backend when requested. Keep the shared false constant and raw clauses for exact
accounting. Coefficients are nonnegative; output is the low W bits even on overflow.
"""
from .cell_inputs import validate


def emit(circuit, terms, width, *, addition='full'):
    if type(width) is not int or width < 0:
        raise ValueError('nonnegative integer word width required')
    if type(addition) is not str or addition not in ('full', 'modular'):
        raise ValueError('full or modular word addition required')
    terms = tuple(terms)
    if any(not isinstance(term, (tuple, list)) or len(term) != 2 for term in terms):
        raise ValueError('literal/coefficient pairs required')
    if any(type(coefficient) is not int or coefficient < 0 for _, coefficient in terms):
        raise ValueError('nonnegative integer coefficients required')
    validate(circuit, tuple(literal for literal, _ in terms))
    if circuit.false is None:
        raise ValueError('weighted sum requires a false constant')
    validate(circuit, (circuit.false,))

    def masked(literal, coefficient):
        return tuple(literal if coefficient >> i & 1 else circuit.false for i in range(width))

    if not terms:
        return (circuit.false,) * width
    word = masked(*terms[0])
    for term in terms[1:]:
        word = (circuit.add_words(word, masked(*term)) if addition == 'full' else
                circuit.add_words_modular(word, masked(*term)))
    return word
