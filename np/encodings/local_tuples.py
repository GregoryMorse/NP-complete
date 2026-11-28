"""Pure local-tuple graph layout with a certified clique partition bound."""

from dataclasses import dataclass
from itertools import combinations
from np.graphs import Graph


@dataclass(frozen=True)
class Layout:
    graph: Graph
    independent_bound: int
    encode: object
    decode: object
    contradiction: bool = False


def build(p):
    from np.classic import local_choices

    clauses, choices = local_choices(p)
    if () in clauses:
        return Layout(Graph(0, (), False), 1, lambda w: (), lambda w: (), True)
    edges = [(2 * i, 2 * i + 1) for i in range(p.nvars)]
    blocks = []
    v = 2 * p.nvars
    for variables, allowed in choices:
        block = tuple(range(v, v + len(allowed)))
        v += len(allowed)
        blocks.append(block)
        edges.extend(combinations(block, 2))
        for vertex, bits in zip(block, allowed):
            edges.extend((2 * i + int(not b), vertex) for i, b in zip(variables, bits))

    def encode(w):
        selected = {2 * i + int(b) for i, b in enumerate(w)}
        for block, (variables, allowed) in zip(blocks, choices):
            selected.add(block[allowed.index(tuple(w[i] for i in variables))])
        return tuple(i in selected for i in range(v))

    return Layout(
        Graph(v, tuple(edges), False),
        p.nvars + len(clauses),
        encode,
        lambda w: tuple(w[2 * i + 1] for i in range(p.nvars)),
    )
