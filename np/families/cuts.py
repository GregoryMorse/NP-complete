"""Unordered graph cuts and exact boundary-message search."""

from np.graphs import Graph
from dataclasses import dataclass
from np.classic import _bits, signed_bits
from .common import Profile


@dataclass(frozen=True)
class MaxCut(Profile):
    graph: Graph
    threshold: int

    def __post_init__(self):
        if self.graph.directed or type(self.threshold) is not int:
            raise ValueError("undirected graph/signed threshold required")

    @property
    def parameters(self):
        return dict(
            n_v=self.graph.nvertices,
            m_e=len(self.graph.edges),
            k=self.threshold,
            b_k=signed_bits((self.threshold,)),
            witness_bits=self.graph.nvertices,
            complementation="quotiented_first_false",
        )

    def accepts(self, w):
        return (
            _bits(w, self.graph.nvertices)
            and (not w or not w[0])
            and sum(w[a] != w[b] for a, b in self.graph.edges) >= self.threshold
        )


def cut_models(p):
    from np.families.cut_paths import models as path_elimination_models

    yield from path_elimination_models(p)
