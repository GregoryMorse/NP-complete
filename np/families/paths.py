"""Specified-end directed Hamiltonian paths."""

from np.graphs import Graph
from np.rubin import HamiltonianPath
from dataclasses import dataclass
from .common import Profile


@dataclass(frozen=True)
class STPath(Profile):
    graph: Graph
    start: int
    end: int

    def __post_init__(self):
        if not self.graph.directed or any(
            type(v) is not int or not 0 <= v < self.graph.nvertices
            for v in (self.start, self.end)
        ):
            raise ValueError("directed graph with valid endpoints required")

    @property
    def parameters(self):
        return HamiltonianPath(self.graph).parameters | dict(
            endpoints="specified", s=self.start, t=self.end, empty_path="not_in_domain"
        )

    def accepts(self, w):
        return (
            HamiltonianPath(self.graph).accepts(w)
            and bool(w)
            and w[0] == self.start
            and w[-1] == self.end
        )
