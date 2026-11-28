"""Canonical nonempty simple paths/cycles with a signed vertex threshold."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import permutations, combinations
from math import comb, factorial, perm
from np.graphs import Graph, cycles
from np.rubin import HamiltonianPath, paths
from np.classic import signed_bits
from .common import Profile
from .independent_sets import components, indices
from .partitions import adjacency

KINDS = ("longest-path", "longest-cycle")


@dataclass(frozen=True)
class LongestWalk(Profile):
    graph: Graph
    threshold: int
    kind: str = "longest-path"

    def __post_init__(self):
        if (
            not isinstance(self.graph, Graph)
            or self.graph.directed
            or type(self.threshold) is not int
            or self.kind not in KINDS
        ):
            raise ValueError(
                "simple undirected graph, signed integer threshold and path/cycle kind required"
            )

    @property
    def cyclic(self):
        return self.kind == "longest-cycle"

    @property
    def minimum(self):
        return max(3 if self.cyclic else 1, self.threshold)

    @property
    def parameters(self):
        n = self.graph.nvertices
        m = len(self.graph.edges)
        b = max(1, (n - 1).bit_length())
        return dict(
            n_v=n,
            m_e=m,
            k=self.threshold,
            b_k=signed_bits((self.threshold,)),
            directed=False,
            loops=False,
            parallel_edges=False,
            vertex_id_bits=b,
            graph_endpoint_payload_bits=2 * m * b,
            integer_payload_bits=signed_bits((self.threshold,)),
            kind=self.kind,
            threshold_semantics="at_least",
            length_unit="vertices",
            minimum_vertices=self.minimum,
            empty_witness=False,
            rotation="quotiented" if self.cyclic else "not_applicable",
            reversal="quotiented",
            witness="variable_length_vertex_tuple",
            witness_length_bits=max(1, n.bit_length()),
            witness_bits=n * b + max(1, n.bit_length()),
        )

    def accepts(self, w):
        n = self.graph.nvertices
        if (
            not isinstance(w, tuple)
            or not self.minimum <= len(w) <= n
            or any(type(v) is not int or not 0 <= v < n for v in w)
            or len(set(w)) != len(w)
        ):
            return False
        edges = set(self.graph.edges)
        if any(tuple(sorted((a, b))) not in edges for a, b in zip(w, w[1:])):
            return False
        if self.cyclic:
            return (
                tuple(sorted((w[-1], w[0]))) in edges
                and w[0] == min(w)
                and w[1] < w[-1]
            )
        return len(w) == 1 or w[0] < w[-1]


def models(p):
    n = p.graph.nvertices
    if p.minimum > n:
        return
    if p.minimum == n:
        yield from cycles(p.graph) if p.cyclic else paths(HamiltonianPath(p.graph))
        return
    adj = adjacency(p.graph)
    full = (1 << n) - 1
    for root in range(n):
        allowed = full & ~((1 << (root + 1)) - 1) if p.cyclic else full
        stack = [((root,), 1 << root)]
        while stack:
            w, used = stack.pop()
            last = w[-1]
            if len(w) >= p.minimum:
                if p.cyclic:
                    if adj[last] & (1 << root) and w[1] < last:
                        yield w
                elif len(w) == 1 or root < last:
                    yield w
            for v in indices(adj[last] & allowed & ~used):
                stack.append((w + (v,), used | (1 << v)))


def _component_count(p, adj, group):
    vs = tuple(indices(group))
    n = len(vs)
    lower = p.minimum
    if lower > n:
        return 0
    m = sum((adj[v] & group).bit_count() for v in vs) // 2
    if m == n * (n - 1) // 2:
        if p.cyclic:
            return sum(comb(n, j) * factorial(j - 1) // 2 for j in range(lower, n + 1))
        return (n if lower <= 1 else 0) + sum(
            comb(n, j) * factorial(j) // 2 for j in range(max(2, lower), n + 1)
        )
    # A connected N-1-edge component is a tree: one path per vertex pair.
    if m == n - 1:
        if p.cyclic:
            return 0
        total = 0
        for root in vs:
            seen = 1 << root
            queue = [(root, 1)]
            for v, length in queue:
                if v >= root and length >= lower:
                    total += 1
                for u in indices(adj[v] & group & ~seen):
                    seen |= 1 << u
                    queue.append((u, length + 1))
        return total
    if all((adj[v] & group).bit_count() == 2 for v in vs):
        return 1 if p.cyclic else n * (n - lower + 1)
    if n > 22 or p.minimum == n:
        # Preserve the mature Hamiltonian kernel and avoid unbounded DP memory.
        graph = Graph(
            n,
            tuple(
                (i, j)
                for i, j in combinations(range(n), 2)
                if adj[vs[i]] & (1 << vs[j])
            ),
            False,
        )
        return sum(1 for _ in models(LongestWalk(graph, p.threshold, p.kind)))
    total = 0
    for root in vs:
        allowed = group & ~((1 << (root + 1)) - 1) if p.cyclic else group
        layer = {(1 << root, root): 1}
        while layer:
            next_layer = defaultdict(int)
            for (used, last), weight in layer.items():
                if used.bit_count() >= lower:
                    if p.cyclic:
                        if adj[last] & (1 << root):
                            total += weight
                    elif used.bit_count() == 1 or root < last:
                        total += weight
                for v in indices(adj[last] & allowed & ~used):
                    next_layer[used | (1 << v), v] += weight
            layer = next_layer
    # Every simple undirected cycle of length >=3 has two orientations.
    return total // 2 if p.cyclic else total


def count(p):
    if p.minimum > p.graph.nvertices:
        return 0
    adj = adjacency(p.graph)
    return sum(
        _component_count(p, adj, group)
        for group in components(adj, (1 << len(adj)) - 1)
    )


def oracle_work(p, cap):
    n = p.graph.nvertices
    total = 0
    for j in range(p.minimum, n + 1):
        total += perm(n, j)
        if total > cap:
            break
    return total


def brute(p):
    return (
        w
        for j in range(p.minimum, p.graph.nvertices + 1)
        for w in permutations(range(p.graph.nvertices), j)
        if p.accepts(w)
    )
