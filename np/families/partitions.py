"""Unordered vertex clique partitions and native block-polynomial search."""

from dataclasses import dataclass
from itertools import combinations
from functools import lru_cache
from np.graphs import Graph
from np.classic import signed_bits
from .common import Profile
from .independent_sets import indices, components, multiply


def complement(graph):
    if graph.directed:
        raise ValueError("undirected graph required")
    edges = set(graph.edges)
    return Graph(
        graph.nvertices,
        tuple(e for e in combinations(range(graph.nvertices), 2) if e not in edges),
        False,
    )


@dataclass(frozen=True)
class CliquePartition(Profile):
    graph: Graph
    threshold: int

    kind = "vertex-clique-partition"

    def __post_init__(self):
        if (
            not isinstance(self.graph, Graph)
            or self.graph.directed
            or type(self.threshold) is not int
        ):
            raise ValueError(
                "simple undirected graph and signed integer block bound required"
            )

    @property
    def parameters(self):
        n, m, k = self.graph.nvertices, len(self.graph.edges), self.threshold
        cap = min(n, max(0, k))
        vb = max(1, (n - 1).bit_length())
        bb = max(1, (cap - 1).bit_length())
        return dict(
            n_v=n,
            m_e=m,
            k=k,
            b_k=signed_bits((k,)),
            directed=False,
            loops=False,
            parallel_edges=False,
            vertex_id_bits=vb,
            block_id_bits=bb,
            graph_endpoint_payload_bits=2 * m * vb,
            integer_payload_bits=signed_bits((k,)),
            kind=self.kind,
            threshold_semantics="at_most",
            blocks="unordered_nonempty",
            witness="restricted_growth_vertex_labels",
            witness_bits=n * bb,
        )

    def accepts(self, w):
        n = self.graph.nvertices
        if not isinstance(w, tuple) or len(w) != n or self.threshold < 0:
            return False
        highest = -1
        for value in w:
            if (
                type(value) is not int
                or not 0 <= value < self.threshold
                or value > highest + 1
            ):
                return False
            highest = max(highest, value)
        edges = set(self.graph.edges)
        return all(
            w[a] != w[b] or (a, b) in edges for a, b in combinations(range(n), 2)
        )


def adjacency(graph):
    rows = [0] * graph.nvertices
    for a, b in graph.edges:
        rows[a] |= 1 << b
        rows[b] |= 1 << a
    return tuple(rows)


def root_cliques(adj, mask):
    """Every clique containing the least remaining vertex, exactly once."""
    root = mask & -mask
    i = root.bit_length() - 1
    stack = [(root, mask & adj[i])]
    while stack:
        chosen, candidates = stack.pop()
        yield chosen
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            j = bit.bit_length() - 1
            stack.append((chosen | bit, candidates & adj[j]))


def models(p):
    if p.threshold < 0:
        return
    n = p.graph.nvertices
    adj = adjacency(p.graph)
    stack = [(0, (), ())]
    while stack:
        i, blocks, values = stack.pop()
        if i == n:
            yield values
            continue
        if len(blocks) < p.threshold:
            stack.append((i + 1, blocks + (1 << i,), values + (len(blocks),)))
        for j, block in enumerate(blocks):
            if block & ~adj[i] == 0:
                updated = blocks[:j] + (block | (1 << i),) + blocks[j + 1 :]
                stack.append((i + 1, updated, values + (j,)))


def stirling(n, limit):
    row = (1,)
    for i in range(n):
        row = (0,) + tuple(
            (row[j - 1] if j <= len(row) else 0) + (j * row[j] if j < len(row) else 0)
            for j in range(1, min(i + 1, limit) + 1)
        )
    return row


def cardinality_polynomial(graph, limit=None):
    """Coefficient j counts partitions into j nonempty clique blocks.

    Components cannot share a clique block. Complete residuals use Stirling
    numbers; all other branches choose the block of the least vertex.
    """
    adj = adjacency(graph)
    n = graph.nvertices
    limit = n if limit is None else min(n, max(0, limit))
    initial = (1 << n) - 1
    cache = {0: (1,)}
    actions = {}
    stack = [initial]
    while stack:
        mask = stack[-1]
        if mask in cache:
            stack.pop()
            continue
        vertices = tuple(indices(mask))
        if all(adj[v] & mask == mask ^ (1 << v) for v in vertices):
            cache[mask] = stirling(len(vertices), limit)
            continue
        if mask not in actions:
            groups = components(adj, mask)
            actions[mask] = (
                ("product", groups)
                if len(groups) > 1
                else ("block", tuple(mask ^ group for group in root_cliques(adj, mask)))
            )
        name, deps = actions[mask]
        missing = tuple(d for d in deps if d not in cache)
        if missing:
            stack.extend(missing)
            continue
        if name == "product":
            result = (1,)
            for d in deps:
                result = multiply(result, cache[d])[: limit + 1]
        else:
            result = [0] * (min(mask.bit_count(), limit) + 1)
            for d in deps:
                for j, value in enumerate(cache[d][:limit]):
                    result[j + 1] += value
            result = tuple(result)
        cache[mask] = result
    return cache[initial]


def count(p):
    if p.threshold < 0:
        return 0
    value = structured_count(p.graph, p.threshold)
    if value is not None:
        return value
    if p.graph.nvertices > 18:
        return sum(1 for _ in models(p))
    return sum(cardinality_polynomial(p.graph, p.threshold))


@lru_cache(128)
def structured_count(graph, bound):
    """Cluster components or chordal conflicts, including all block counts.

    A simplicial conflict vertex with d remaining neighbors multiplies the
    chromatic polynomial by q-d. In the falling-factorial basis this changes
    coefficient j to old[j-1]+(j-d)*old[j]. No labeled-color division is used.
    Return None when this fast structural kernel does not apply.
    """
    if bound < 0:
        return 0
    n = graph.nvertices
    limit = min(n, bound)
    adj = adjacency(graph)
    full = (1 << n) - 1
    groups = components(adj, full)
    if all(
        all(adj[v] & group == group ^ (1 << v) for v in indices(group))
        for group in groups
    ):
        result = (1,)
        for group in groups:
            result = multiply(result, stirling(group.bit_count(), limit))[: limit + 1]
        return sum(result)
    conflicts = tuple(full ^ (1 << i) ^ row for i, row in enumerate(adj))
    mask = full
    degrees = []
    while mask:
        for v in indices(mask):
            neighbors = conflicts[v] & mask
            if all(
                (neighbors ^ (1 << u)) & ~conflicts[u] == 0 for u in indices(neighbors)
            ):
                degrees.append(neighbors.bit_count())
                mask ^= 1 << v
                break
        else:
            return None
    row = (1,)
    for d in reversed(degrees):
        row = tuple(
            (row[j - 1] if j else 0) + (j - d) * (row[j] if j < len(row) else 0)
            for j in range(min(len(row), limit) + 1)
        )
    return sum(row)


def oracle_work(p, cap):
    """A capped product bound for an independent restricted-label oracle."""
    work = 1
    if p.threshold < 0:
        return 0
    for i in range(p.graph.nvertices):
        work *= min(i + 1, p.threshold)
        if work > cap:
            break
    return work


def brute(p):
    from itertools import product

    return (
        w
        for w in product(
            *(range(min(i + 1, max(0, p.threshold))) for i in range(p.graph.nvertices))
        )
        if p.accepts(w)
    )
