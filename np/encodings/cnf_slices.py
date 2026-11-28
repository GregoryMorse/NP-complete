"""Substitute a complete assignment to the suffix coordinates of a CNF."""
from ..model import CNF


def restrict_prefix(formula, boundary, tag):
    if type(boundary) is not int or not 0 <= boundary <= formula.nvars:
        raise ValueError('boundary dimension must be an integer within the declared domain')
    tag = tuple(tag)
    if len(tag) != formula.nvars-boundary or any(type(flag) is not bool for flag in tag):
        raise ValueError('a complete Boolean suffix assignment is required')
    rows = []
    for row in formula.clauses:
        if any(tag[abs(lit)-boundary-1] == (lit > 0) for lit in row if abs(lit) > boundary):
            continue
        rows.append(tuple(lit for lit in row if abs(lit) <= boundary))
    return CNF(boundary, tuple(rows))
