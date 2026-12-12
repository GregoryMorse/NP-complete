"""Binary ILP for cut feasibility with possibly undercounted edge flags."""

from np.classic import _ilp


def decision_ilp(source):
    n = source.graph.nvertices
    edges = source.graph.edges
    size = n + len(edges)
    matrix, rhs = [], []
    for flag, (first, second) in enumerate(edges, n):
        upper = [0] * size
        upper[first], upper[second], upper[flag] = -1, -1, 1
        cap = [0] * size
        cap[first], cap[second], cap[flag] = 1, 1, 1
        matrix.extend((upper,cap))
        rhs.extend((0,2))
    if n:
        matrix.append([1] + [0] * (size-1))
        rhs.append(0)
    matrix.append([0] * n + [-1] * len(edges))
    rhs.append(-source.threshold)
    return _ilp(size,matrix,rhs)
