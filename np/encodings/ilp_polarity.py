"""Boolean ILP variable complements with exact ordinary witness semantics."""


def flip_prefix(word, size):
    word = tuple(word)
    if type(size) is not int or not 0 <= size <= len(word) or any(type(x) is not bool for x in word):
        raise ValueError('Boolean word and a valid prefix size required')
    return tuple(not value if i < size else value for i, value in enumerate(word))


def flip_mask(word, mask):
    word, mask = tuple(word), tuple(mask)
    if len(word) != len(mask) or any(type(x) is not bool for x in (*word, *mask)):
        raise ValueError('equal-length strictly Boolean word and mask required')
    return tuple(a != b for a, b in zip(word, mask))


def complement_variables(problem, mask):
    """Return A' y <= b-A*t, where x=t+(1-2t)y, with minimum fields.

    Every Boolean mask is valid. This operation preserves variables, rows,
    nonzeros and all ordinary solutions under XOR with the mask. Choosing
    a best mask is a separate optimization problem.
    """
    from ..classic import BinaryILP, _ilp
    if not isinstance(problem, BinaryILP):
        raise ValueError('Boolean ILP instance required')
    mask = tuple(mask)
    if len(mask) != problem.nvars or any(type(x) is not bool for x in mask):
        raise ValueError('one Boolean mask value per variable required')
    matrix = tuple(tuple(-a if bit else a for a, bit in zip(row, mask)) for row in problem.matrix)
    rhs = tuple(bound-sum(a for a, bit in zip(row, mask) if bit)
                for row, bound in zip(problem.matrix, problem.rhs))
    return _ilp(problem.nvars, matrix, rhs)
