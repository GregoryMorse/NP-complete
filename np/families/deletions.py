"""Full bounded vertex/arc deletion relations with independent predicates."""

from dataclasses import dataclass
from functools import cached_property
from itertools import combinations
from math import comb
from np.classic import _bits, signed_bits
from np.graphs import Graph
from .common import Profile

KINDS = (
    "feedback-vertex-set",
    "directed-feedback-vertex-set",
    "directed-feedback-arc-set",
    "odd-cycle-transversal",
)


@dataclass(frozen=True)
class GraphDeletion(Profile):
    graph: Graph
    threshold: int
    kind: str = "feedback-vertex-set"

    def __post_init__(self):
        if (
            not isinstance(self.graph, Graph)
            or self.kind not in KINDS
            or type(self.threshold) is not int
        ):
            raise ValueError(
                "a graph, integer bound and supported deletion relation are required"
            )
        if self.graph.directed != self.kind.startswith("directed-"):
            raise ValueError("direction does not match deletion relation")

    @property
    def arcs(self):
        return self.kind == "directed-feedback-arc-set"

    @property
    def slots(self):
        return len(self.graph.edges) if self.arcs else self.graph.nvertices

    @property
    def parameters(self):
        n = self.graph.nvertices
        m = len(self.graph.edges)
        return dict(
            n_v=n,
            **{"m_a" if self.graph.directed else "m_e": m},
            directed=self.graph.directed,
            loops=False,
            parallel_edges=False,
            vertex_id_bits=max(1, (n - 1).bit_length()),
            k=self.threshold,
            b_k=signed_bits((self.threshold,)),
            kind=self.kind,
            deleted_unit="arcs" if self.arcs else "vertices",
            threshold_semantics="at_most",
            minimal_only=False,
            slot_id_bits=max(1, (self.slots - 1).bit_length()),
            graph_endpoint_payload_bits=2 * m * max(1, (n - 1).bit_length()),
            integer_payload_bits=signed_bits((self.threshold,)),
            witness_bits=self.slots,
        )

    @cached_property
    def _outgoing(self):
        rows = [[] for _ in range(self.graph.nvertices)]
        for j, (a, b) in enumerate(self.graph.edges):
            rows[a].append((b, j))
        return tuple(tuple(row) for row in rows)

    @cached_property
    def _indegree(self):
        degree = [0] * self.graph.nvertices
        for a, b in self.graph.edges:
            degree[b] += 1
        return tuple(degree)

    def accepts(self, w):
        if not _bits(w, self.slots):
            return False
        deleted = sum(w)
        if deleted > self.threshold:
            return False
        n = self.graph.nvertices
        if self.graph.directed:
            if self.arcs:
                degree = list(self._indegree)
                for j, yes in enumerate(w):
                    if yes:
                        degree[self.graph.edges[j][1]] -= 1
                queue = [a for a in range(n) if degree[a] == 0]
                expected = n
            else:
                degree = [0] * n
                for a, row in enumerate(self._outgoing):
                    if not w[a]:
                        for b, j in row:
                            if not w[b]:
                                degree[b] += 1
                queue = [a for a in range(n) if not w[a] and degree[a] == 0]
                expected = n - deleted
            processed = 0
            while queue:
                a = queue.pop()
                processed += 1
                for b, j in self._outgoing[a]:
                    if not (w[j] if self.arcs else w[b]):
                        degree[b] -= 1
                        if degree[b] == 0:
                            queue.append(b)
            return processed == expected
        parent = list(range(n))
        parity = [0] * n
        rank = [0] * n

        def root(v):
            trail = []
            total = 0
            while parent[v] != v:
                trail.append((v, parity[v]))
                total ^= parity[v]
                v = parent[v]
            accumulated = 0
            for node, value in reversed(trail):
                accumulated ^= value
                parent[node] = v
                parity[node] = accumulated
            return v, total

        for a, b in self.graph.edges:
            if w[a] or w[b]:
                continue
            x, px = root(a)
            y, py = root(b)
            if x == y:
                if self.kind == "feedback-vertex-set" or px ^ py != 1:
                    return False
            elif rank[x] > rank[y]:
                parent[y] = x
                parity[y] = px ^ py ^ 1
            else:
                parent[x] = y
                parity[x] = px ^ py ^ 1
                if rank[x] == rank[y]:
                    rank[y] += 1
        return True


def models(p):
    from .deletion_search import models as search

    return search(p)


def count(p):
    from .deletion_search import count as search

    return search(p)


def oracle_work(p, limit):
    total = 0
    for size in range(min(p.slots, p.threshold) + 1):
        total += comb(p.slots, size)
        if total > limit:
            return limit + 1
    return total


def brute(p):
    for size in range(min(p.slots, p.threshold) + 1):
        for chosen in combinations(range(p.slots), size):
            selected = set(chosen)
            w = tuple(v in selected for v in range(p.slots))
            if p.accepts(w):
                yield w
