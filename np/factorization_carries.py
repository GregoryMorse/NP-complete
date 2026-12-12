"""Carry reachability for unsigned multiplication with partially known operands."""

from dataclasses import dataclass


@dataclass(frozen=True)
class FactorProbing:
    feasible: bool
    fixed: tuple[tuple[int, int, bool], ...]
    probes: int


def _masks(word):
    ones = possible = 0
    for i, bit in enumerate(word):
        if bit is True:
            ones |= 1 << i
        if bit is not False:
            possible |= 1 << i
    return ones, possible


def _column_bounds(left, right):
    left_ones, left_possible = _masks(left)
    right_ones, right_possible = _masks(reversed(right))
    for column in range(len(left) + len(right) - 1):
        offset = column - len(right) + 1
        if offset < 0:
            ones, possible = right_ones >> -offset, right_possible >> -offset
        else:
            ones, possible = right_ones << offset, right_possible << offset
        yield (left_ones & ones).bit_count(), (left_possible & possible).bit_count()


def _carry_possible(number, left, right):
    if not left or not right:
        return number == 0
    minimum = maximum = 0
    for column, (lower, upper) in enumerate(_column_bounds(left, right)):
        digit = (number >> column) & 1
        minimum = (minimum + lower - digit + 1) // 2
        maximum = (maximum + upper - digit) // 2
        if minimum > maximum:
            return False
    return minimum <= number >> (len(left) + len(right) - 1) <= maximum


def _validate(number, left, right):
    if number < 0:
        raise ValueError("the product must be nonnegative")
    if any(bit is not None and type(bit) is not bool for word in (left, right) for bit in word):
        raise ValueError("partial words use True, False or None per bit")


def carry_possible(number, left, right):
    """Decide the independent-column relaxation for little-endian partial words."""
    left, right = tuple(left), tuple(right)
    _validate(number, left, right)
    return _carry_possible(number, left, right)


def factor_bits(number, width, prefix=()):
    """Make a partial word using exact width, oddness and a supplied low prefix."""
    prefix = tuple(prefix)
    if width < 1 or len(prefix) > width:
        raise ValueError("the prefix must fit a positive operand width")
    _validate(number, prefix, ())
    word = list(prefix) + [None] * (width - len(prefix))
    if word[-1] is False or (number & 1 and word[0] is False):
        raise ValueError("prefix contradicts exact width or oddness")
    word[-1] = True
    if number & 1:
        word[0] = True
    return tuple(word)


def _probe(number, left, right, max_probes, possible):
    words = list(left), list(right)
    _validate(number, *words)
    if max_probes < 0:
        raise ValueError("probe budget must be nonnegative")
    if not possible(number, *words):
        return FactorProbing(False, (), 0)
    order = sorted(
        (min(i, len(word) - i - 1), side, i)
        for side, word in enumerate(words) for i, bit in enumerate(word) if bit is None
    )
    fixed = []
    probes = 0
    for _, side, i in order[:max_probes]:
        probes += 1
        word = words[side]
        word[i] = False
        zero = possible(number, *words)
        word[i] = True
        one = possible(number, *words)
        if not zero and not one:
            return FactorProbing(False, tuple(fixed), probes)
        if zero and one:
            word[i] = None
        else:
            word[i] = one
            fixed.append((side, i, one))
    return FactorProbing(True, tuple(fixed), probes)


def _product_interval_possible(number, left, right):
    left_minimum, left_maximum = _masks(left)
    right_minimum, right_maximum = _masks(right)
    return left_minimum * right_minimum <= number <= left_maximum * right_maximum


def probe_product_bounds(number, left, right, *, max_probes=32):
    """Probe using only the minimum and maximum possible product."""
    return _probe(number, left, right, max_probes, _product_interval_possible)


def probe_carries(number, left, right, *, max_probes=32):
    """Learn bits by testing both values in the column relaxation."""
    return _probe(number, left, right, max_probes, _carry_possible)


def carry_units(number, left, right, *, max_probes):
    """Map proved operand bits to units shared across multiplier encodings."""
    words = left, right
    result = probe_carries(number, *(factor_bits(number, len(word)) for word in words),
                          max_probes=max_probes)
    if not result.feasible:
        return ((),)
    return tuple((words[side][i] if value else -words[side][i],) for side, i, value in result.fixed)
