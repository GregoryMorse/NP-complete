"""Labeled, precolored and normalized graph coloring."""

from np.graphs import Graph
from dataclasses import dataclass
from .common import Profile


@dataclass(frozen=True)
class Coloring(Profile):
    graph: Graph
    colors: int
    fixed: tuple = ()
    kind: str = "graph-coloring"

    def __post_init__(self):
        if self.graph.directed or type(self.colors) is not int or self.colors < 0:
            raise ValueError("undirected graph and nonnegative palette required")
        if self.kind not in (
            "graph-coloring",
            "3-coloring",
            "anchored-graph-coloring",
            "anchored-3-coloring",
            "normalized-graph-coloring",
            "normalized-3-coloring",
        ):
            raise ValueError("coloring relation ID")
        if self.kind.endswith("3-coloring") and self.colors != 3:
            raise ValueError("exactly three labeled colors")
        fixed = tuple(sorted(self.fixed))
        object.__setattr__(self, "fixed", fixed)
        if self.fixed and not self.kind.startswith("anchored-"):
            raise ValueError("precolors require a separate anchored ID")
        if len({v for v, c in fixed}) != len(fixed) or any(
            type(v) is not int
            or type(c) is not int
            or not 0 <= v < self.graph.nvertices
            or not 0 <= c < self.colors
            for v, c in fixed
        ):
            raise ValueError("invalid precoloring")

    @property
    def parameters(self):
        n = self.graph.nvertices
        cap = (
            min(n, self.colors) if self.kind.startswith("normalized-") else self.colors
        )
        b = max(1, (cap - 1).bit_length())
        return dict(
            n_v=n,
            m_e=len(self.graph.edges),
            k=self.colors,
            b_k=max(1, self.colors.bit_length()),
            color_bits=b,
            witness_bits=n * b,
            precolored=len(self.fixed),
            kind=self.kind,
            color_permutations="quotiented"
            if self.kind.startswith("normalized-")
            else "retained",
        )

    def accepts(self, w):
        valid = (
            isinstance(w, tuple)
            and len(w) == self.graph.nvertices
            and all(type(c) is int and 0 <= c < self.colors for c in w)
            and all(w[a] != w[b] for a, b in self.graph.edges)
            and all(w[v] == c for v, c in self.fixed)
        )
        return valid and (
            not self.kind.startswith("normalized-")
            or all(c <= 1 + max(w[:i], default=-1) for i, c in enumerate(w))
        )


def coloring_models(p):
    n = p.graph.nvertices
    adj = p.graph.adjacency
    values = [None] * n
    for v, c in p.fixed:
        values[v] = c
    if any(values[a] is not None and values[a] == values[b] for a, b in p.graph.edges):
        return

    def visit():
        free = [v for v in range(n) if values[v] is None]
        if not free:
            yield tuple(values)
            return
        normalized = p.kind.startswith("normalized-")
        v = (
            free[0]
            if normalized
            else max(
                free,
                key=lambda v: (
                    len({values[u] for u in adj[v] if values[u] is not None}),
                    len(adj[v]),
                    -v,
                ),
            )
        )
        forbidden = {values[u] for u in adj[v]}
        limit = (
            min(p.colors, 2 + max(values[:v], default=-1)) if normalized else p.colors
        )
        for c in range(limit):
            if c not in forbidden:
                values[v] = c
                yield from visit()
        values[v] = None

    for w in visit():
        if p.accepts(w):
            yield w


def count(p):
    """Exact elementary chromatic counts, then the native DSATUR fallback."""
    n = p.graph.nvertices
    k = p.colors
    normalized = p.kind.startswith("normalized-")
    if normalized:
        from .partitions import complement, structured_count

        result = structured_count(complement(p.graph), k)
        return result if result is not None else sum(1 for _ in coloring_models(p))
    if not p.graph.edges:
        return k ** (n - len(p.fixed))
    if len(p.graph.edges) == n * (n - 1) // 2:
        if k < n:
            return 0
        used = len(p.fixed)
        if len({c for _, c in p.fixed}) != used:
            return 0
        total = 1
        for i in range(n - used):
            total *= k - used - i
        return total
    return sum(1 for _ in coloring_models(p))
