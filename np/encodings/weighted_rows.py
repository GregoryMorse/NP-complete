"""Exact one-clause recognition for ordinary dense integer inequalities.

The normalization has one independent literal per nonzero coefficient. A
positive threshold is clausal exactly when its light coefficients cannot reach
the threshold. No assignments or auxiliary gadgets are searched.
"""
from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class RowKind:
    kind: str
    clause: tuple
    degree: int
    light_weight: int


def classify_row(row, rhs):
    row = tuple(row)
    if type(rhs) is not int or any(type(a) is not int for a in row):
        raise ValueError('integer row and bound required')
    degree = sum(a for a in row if a > 0)-rhs
    total = sum(abs(a) for a in row)
    if degree <= 0:
        return RowKind('true', (), degree, 0)
    if degree > total:
        return RowKind('false', (), degree, total)
    light = sum(abs(a) for a in row if abs(a) < degree)
    if light < degree:
        clause = tuple(i+1 if a < 0 else -i-1
                       for i, a in enumerate(row) if abs(a) >= degree)
        return RowKind('clause', clause, degree, light)
    return RowKind('general', (), degree, light)


@dataclass(frozen=True, slots=True)
class RowBlock:
    clause: tuple | None
    terms: tuple
    width: int
    bound: int


def blocks(problem, encoding):
    """Return active blocks, or None for a proved impossible row.

    Empty tuples of blocks retain all free source coordinates. The arithmetic
    reference uses exactly the old row order and bit-level circuit layout.
    """
    if type(encoding) is not str or encoding not in ('clausal', 'arithmetic'):
        raise ValueError('unknown weighted-row encoding')
    result = []
    for row, rhs in zip(problem.matrix, problem.rhs):
        recognized = classify_row(row, rhs)
        if recognized.kind == 'false':
            return None
        if recognized.kind == 'true':
            continue
        if encoding == 'clausal' and recognized.kind == 'clause':
            result.append(RowBlock(recognized.clause, (), 0, 0))
        else:
            terms = tuple((i+1 if a > 0 else -i-1, abs(a))
                          for i, a in enumerate(row) if a)
            total = sum(a for _, a in terms)
            bound = rhs+sum(-a for a in row if a < 0)
            result.append(RowBlock(None, terms, total.bit_length(), bound))
    return tuple(result)
