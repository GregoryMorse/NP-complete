"""Variable-minimal raw CNF reference for edgeless labeled colorings."""

from np.model import CNF


def reference(p, factor=1):
    if p.kind not in {"graph-coloring", "3-coloring"} or p.graph.edges or p.colors == 0:
        raise ValueError("the rank codec requires an edgeless raw coloring and a positive palette")
    if type(factor) is not int or factor < 1:
        raise ValueError("the count factor must be a positive integer")
    n = p.graph.nvertices
    upper = p.colors**n * factor - 1
    width = upper.bit_length()
    prefix = []
    clauses = []
    for i in reversed(range(width)):
        if upper & (1 << i):
            prefix.append(-i - 1)
        else:
            clauses.append((*prefix,-i - 1))

    def encode(colors, tag=0):
        rank = sum(c * p.colors**i for i,c in enumerate(colors))
        value = rank * factor + tag
        return tuple(bool(value & (1 << i)) for i in range(width))

    def decode(bits):
        value = sum(1 << i for i,b in enumerate(bits) if b)
        rank, tag = divmod(value, factor)
        labels = []
        for _ in range(n):
            rank, label = divmod(rank, p.colors)
            labels.append(label)
        return tuple(labels),tag

    return CNF(width,tuple(clauses)),encode,decode
