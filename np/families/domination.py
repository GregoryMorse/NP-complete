"""Closed-neighborhood dominating subsets with a cardinality bound."""

from itertools import combinations
from np.graphs import Graph
from dataclasses import dataclass
from np.classic import _bits, signed_bits
from .common import Profile


@dataclass(frozen=True)
class DominatingSet(Profile):
    graph: Graph
    threshold: int

    def __post_init__(self):
        if self.graph.directed or type(self.threshold) is not int:
            raise ValueError("undirected graph and signed bound required")

    @property
    def parameters(self):
        return dict(
            n_v=self.graph.nvertices,
            m_e=len(self.graph.edges),
            k=self.threshold,
            b_k=signed_bits((self.threshold,)),
            witness_bits=self.graph.nvertices,
            neighborhood="closed",
        )

    def accepts(self, w):
        return (
            _bits(w, self.graph.nvertices)
            and sum(w) <= self.threshold
            and all(
                w[v] or any(w[u] for u in adj)
                for v, adj in enumerate(self.graph.adjacency)
            )
        )


def dominating_models(p):
    n = p.graph.nvertices
    masks = [sum(1 << u for u in (v,) + adj) for v, adj in enumerate(p.graph.adjacency)]

    def visit(available, uncovered, budget, chosen):
        if budget < 0:
            return
        if not uncovered:
            free = [v for v in range(n) if available & (1 << v)]
            for k in range(min(budget, len(free)) + 1):
                for extra in combinations(free, k):
                    selected = chosen | sum(1 << v for v in extra)
                    yield tuple(bool(selected & (1 << v)) for v in range(n))
            return
        u = min(
            (u for u in range(n) if uncovered & (1 << u)),
            key=lambda u: (masks[u] & available).bit_count(),
        )
        options = masks[u] & available
        if not options or budget == 0:
            return
        v = max(
            (v for v in range(n) if options & (1 << v)),
            key=lambda v: (masks[v] & uncovered).bit_count(),
        )
        bit = 1 << v
        yield from visit(
            available ^ bit, uncovered & ~masks[v], budget - 1, chosen | bit
        )
        yield from visit(available ^ bit, uncovered, budget, chosen)

    yield from visit((1 << n) - 1, (1 << n) - 1, p.threshold, 0)
