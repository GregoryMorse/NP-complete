"""Labeled list-three-coloring and partial precoloring extension."""

from dataclasses import dataclass
from np.graphs import Graph
from .common import Profile
from .coloring import Coloring, coloring_models, count as coloring_count
from .csp import FiniteCSP, models as csp_models, count as csp_count


@dataclass(frozen=True)
class ListColoring3(Profile):
    graph: object
    lists: tuple

    def __post_init__(self):
        if not isinstance(self.graph, Graph):
            raise ValueError("simple graph required")
        raw = tuple(tuple(row) for row in self.lists)
        if self.graph.directed or len(raw) != self.graph.nvertices:
            raise ValueError("one color list per undirected vertex")
        if any(type(c) is not int or not 0 <= c < 3 for row in raw for c in row):
            raise ValueError("list colors are labeled 0,1,2")
        object.__setattr__(self, "lists", tuple(tuple(sorted(set(row))) for row in raw))

    @property
    def parameters(self):
        n = self.graph.nvertices
        return dict(
            n_v=n,
            m_e=len(self.graph.edges),
            k=3,
            list_entries=sum(map(len, self.lists)),
            empty_lists=self.lists.count(()),
            list_payload_bits=2 * sum(map(len, self.lists)),
            vertex_id_bits=max(1, (n - 1).bit_length()),
            witness_bits=2 * n,
            kind="list-3-coloring",
            labeled_colors=True,
        )

    def accepts(self, w):
        return (
            isinstance(w, tuple)
            and len(w) == self.graph.nvertices
            and all(
                type(c) is int and c in allowed for c, allowed in zip(w, self.lists)
            )
            and all(w[a] != w[b] for a, b in self.graph.edges)
        )


@dataclass(frozen=True)
class Precoloring3(Profile):
    graph: object
    fixed: tuple = ()

    def __post_init__(self):
        if not isinstance(self.graph, Graph):
            raise ValueError("simple graph required")
        checked = Coloring(self.graph, 3, self.fixed, "anchored-3-coloring")
        object.__setattr__(self, "fixed", checked.fixed)

    @property
    def parameters(self):
        return {
            **Coloring(self.graph, 3, self.fixed, "anchored-3-coloring").parameters,
            "kind": "precoloring-extension-3",
        }

    def accepts(self, w):
        return Coloring(self.graph, 3, self.fixed, "anchored-3-coloring").accepts(w)


def color_lists(p):
    if isinstance(p, ListColoring3):
        return p.lists
    fixed = dict(p.fixed)
    return tuple(
        (fixed[v],) if v in fixed else (0, 1, 2) for v in range(p.graph.nvertices)
    )


def csp_view(p):
    domains = color_lists(p)
    tables = tuple(
        ((a, b), tuple((x, y) for x in domains[a] for y in domains[b] if x != y))
        for a, b in p.graph.edges
    )
    return FiniteCSP(domains, tables, "binary-csp")


def models(p):
    if isinstance(p, Precoloring3):
        return coloring_models(Coloring(p.graph, 3, p.fixed, "anchored-3-coloring"))
    return csp_models(csp_view(p))


def count(p):
    if isinstance(p, Precoloring3):
        return coloring_count(Coloring(p.graph, 3, p.fixed, "anchored-3-coloring"))
    return csp_count(csp_view(p))
