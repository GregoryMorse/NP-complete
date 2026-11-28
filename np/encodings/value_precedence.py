"""Functional binary prefix maxima for canonical restricted-growth labels."""


def less_equal(logic, left, right):
    if len(left) != len(right):
        raise ValueError("equal word widths required")
    if left == right or all(v == logic.false for v in left):
        return logic.true
    less, equal = logic.false, logic.true
    for a, b in reversed(tuple(zip(left, right))):
        less = logic.or_(less, logic.and_(equal, logic.and_(-a, b)))
        equal = logic.and_(equal, -logic.xor(a, b))
    return logic.or_(less, equal)


def increment(logic, word):
    carry = logic.true
    result = []
    for bit in word:
        result.append(logic.xor(bit, carry))
        carry = logic.and_(bit, carry)
    return tuple(result) + (carry,)


def maximum(logic, left, right):
    if len(left) != len(right):
        raise ValueError("equal word widths required")
    if left == right or all(v == logic.false for v in left):
        return tuple(right)
    if all(v == logic.false for v in right):
        return tuple(left)
    choose_right = less_equal(logic, left, right)
    return tuple(
        logic.or_(logic.and_(choose_right, b), logic.and_(-choose_right, a))
        for a, b in zip(left, right)
    )
