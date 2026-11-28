"""Signed equalities with one-bit RHS fields and explicit free-bit padding.

These helpers preserve ordinary Boolean witnesses. Free-bit padding has a
known factor two and is a testing reference when the exact form is smaller.
"""
from np.classic import BinaryILP, signed_bits


def append_free_bit(problem):
    """Append one unconstrained bit, retaining declared signed field widths."""
    if not isinstance(problem, BinaryILP):
        raise ValueError('a Boolean ILP instance is required')
    return BinaryILP(problem.nvars + 1, [row + (0,) for row in problem.matrix],
                     problem.rhs, problem.coefficient_bits, problem.rhs_bits)


def unit_rhs_equality(coefficients, target, *, division=False):
    """Encode sum(a_i*x_i)=target; the appended forced bit is always true.

    With division=True a final independent bit doubles every valid fiber.
    """
    coefficients = tuple(coefficients)
    if type(target) is not int or any(type(a) is not int for a in coefficients):
        raise ValueError('signed integer coefficients and target are required')
    if type(division) is not bool:
        raise ValueError('division must be Boolean')
    matrix = (coefficients + (-target,),
              tuple(-a for a in coefficients) + (target - 1,))
    exact = BinaryILP(len(coefficients) + 1, matrix, (0, -1),
                      signed_bits(a for row in matrix for a in row), 1)
    return append_free_bit(exact) if division else exact


def projected_xor_unit(free_bits=0):
    """Layout: free tag bits, forced true bit, retained x,y with x != y."""
    if type(free_bits) is not int or free_bits < 0:
        raise ValueError('a nonnegative free-bit count is required')
    return BinaryILP(free_bits + 3,
                     ((0,) * free_bits + (-1, 1, 1),
                      (0,) * (free_bits + 1) + (-1, -1)), (0, -1), 2, 1)
