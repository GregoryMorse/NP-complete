"""Unsigned multiplier circuits with least-significant-bit-first wires."""

from .cell_inputs import validate
from .logic import Logic
from .ntt import emit_ntt_product


def _pad(word, width, zero):
    return word[:width] + (zero,) * max(0, width - len(word))


def _add(logic, left, right, width):
    return logic.c.add_words_modular(
        _pad(left, width, logic.false), _pad(right, width, logic.false)
    )


def _subtract(logic, left, right, width):
    # Two's-complement arithmetic modulo the output width.
    complement = tuple(-bit for bit in _pad(right, width, logic.false))
    negated = _add(logic, complement, (logic.true,), width)
    return _add(logic, left, negated, width)


def _schoolbook(logic, left, right):
    width = len(left) + len(right)
    result = (logic.false,) * width
    for position, selector in enumerate(right):
        row = (logic.false,) * position + tuple(logic.and_(bit, selector) for bit in left)
        result = _add(logic, result, row, width)
    return result


def _carry_save(logic, left, right):
    width = len(left) + len(right)
    if not left or not right:
        return (logic.false,) * width
    columns = [[] for _ in range(width)]
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            columns[i + j].append(logic.and_(a, b))
    for i, column in enumerate(columns):
        while len(column) > 2:
            total, carry = logic.c.full_adder(column.pop(), column.pop(), column.pop())
            column.append(total)
            if i + 1 < width:
                columns[i + 1].append(carry)
    upper = tuple(column[0] if column else logic.false for column in columns)
    lower = tuple(column[1] if len(column) == 2 else logic.false for column in columns)
    return _add(logic, upper, lower, width)


def _karatsuba(logic, left, right):
    size = max(len(left), len(right))
    if size <= 4 or not left or not right:
        return _schoolbook(logic, left, right)
    width = len(left) + len(right)
    split = size // 2
    left = _pad(left, size, logic.false)
    right = _pad(right, size, logic.false)
    low = _karatsuba(logic, left[:split], right[:split])
    high = _karatsuba(logic, left[split:], right[split:])
    sum_width = size - split + 1
    left_sum = _add(logic, left[:split], left[split:], sum_width)
    right_sum = _add(logic, right[:split], right[split:], sum_width)
    cross = _karatsuba(logic, left_sum, right_sum)
    cross = _subtract(logic, cross, low, len(cross))
    cross = _subtract(logic, cross, high, len(cross))
    result = _add(logic, low, (logic.false,) * split + cross, width)
    return _add(logic, result, (logic.false,) * (2 * split) + high, width)


def emit_product(circuit, left, right, *, encoding="schoolbook"):
    """Return wires for the full unsigned product, with no truncated operand bits."""
    left, right = tuple(left), tuple(right)
    validate(circuit, left + right)
    logic = Logic(circuit)
    if encoding == "schoolbook":
        return _schoolbook(logic, left, right)
    if encoding == "karatsuba":
        return _karatsuba(logic, left, right)
    if encoding == "carry-save":
        return _carry_save(logic, left, right)
    if encoding == "ntt":
        return emit_ntt_product(circuit, left, right)
    raise ValueError("unknown multiplier encoding")
