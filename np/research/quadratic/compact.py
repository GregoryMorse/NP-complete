"""Reference implementation for the two-row product encoding."""

from np.classic import BinaryILP, signed_bits


def compact_ilp(source):
    n = source.nvars + len(source.quadratic)
    matrix, rhs = [], []
    for output, (first, second, _) in enumerate(source.quadratic, source.nvars):
        upper = [0] * n
        upper[first], upper[second], upper[output] = -1, -1, 2
        lower = [0] * n
        lower[first], lower[second], lower[output] = 1, 1, -1
        matrix.extend((tuple(upper), tuple(lower)))
        rhs.extend((0, 1))
    matrix.append(source.linear + tuple(a for _, _, a in source.quadratic))
    rhs.append(source.budget - source.constant)
    return BinaryILP(n, tuple(matrix), tuple(rhs),
                     signed_bits(a for row in matrix for a in row), signed_bits(rhs))
