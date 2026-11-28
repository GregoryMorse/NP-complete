"""Native homomorphisms and directed/undirected labeled embeddings."""

from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, product, permutations
from math import perm, factorial, prod
from np.graphs import Graph
from .common import Profile
from .all_different import supported_domains

KINDS = ("graph-homomorphism", "subgraph-isomorphism", "induced-subgraph-isomorphism")


@dataclass(frozen=True)
class GraphMapping(Profile):
    pattern: object
    host: object
    kind: str = "graph-homomorphism"

    def __post_init__(self):
        if not isinstance(self.pattern, Graph) or not isinstance(self.host, Graph):
            raise ValueError("two simple graphs required")
        if self.pattern.directed != self.host.directed or self.kind not in KINDS:
            raise ValueError(
                "matching graph directions and a graph-map relation required"
            )

    @property
    def injective(self):
        return self.kind != "graph-homomorphism"

    @property
    def induced(self):
        return self.kind == "induced-subgraph-isomorphism"

    @property
    def parameters(self):
        n, h = self.pattern.nvertices, self.host.nvertices
        b = max(1, (h - 1).bit_length())
        return dict(
            n_G=n,
            m_G=len(self.pattern.edges),
            n_H=h,
            m_H=len(self.host.edges),
            directed=self.pattern.directed,
            loops=False,
            pattern_id_bits=max(1, (n - 1).bit_length()),
            host_id_bits=b,
            witness_bits=n * b,
            injective=self.injective,
            induced=self.induced,
            count_images=False,
            kind=self.kind,
        )

    def accepts(self, w):
        n, h = self.pattern.nvertices, self.host.nvertices
        if (
            not isinstance(w, tuple)
            or len(w) != n
            or any(type(a) is not int or not 0 <= a < h for a in w)
        ):
            return False
        if self.injective and len(set(w)) != n:
            return False
        a, b = self.pattern.adjacency, self.host.adjacency
        if not all(w[v] in b[w[u]] for u, row in enumerate(a) for v in row):
            return False
        return not self.induced or all(
            (v in a[u]) == (w[v] in b[w[u]])
            for u in range(n)
            for v in range(n)
            if u != v
        )


def relation_tags(p, *, include_injectivity=True):
    adjacency = p.pattern.adjacency
    pairs = (
        combinations(range(p.pattern.nvertices), 2)
        if p.induced or p.injective and include_injectivity
        else sorted({tuple(sorted((i, j))) for i, j in p.pattern.edges})
    )
    return tuple(
        (i, j, (j in adjacency[i], i in adjacency[j], p.induced, p.injective))
        for i, j in pairs
        if p.injective or j in adjacency[i] or i in adjacency[j]
    )


def support_rows(p, tag):
    forward, reverse, induced, injective = tag
    h = p.host.nvertices
    full = (1 << h) - 1
    out = tuple(sum(1 << j for j in row) for row in p.host.adjacency)
    incoming = [0] * h
    for i, row in enumerate(p.host.adjacency):
        for j in row:
            incoming[j] |= 1 << i
    supports = []
    for i in range(h):
        allowed = full
        if forward:
            allowed &= out[i]
        elif induced:
            allowed &= full ^ out[i]
        if reverse:
            allowed &= incoming[i]
        elif induced:
            allowed &= full ^ incoming[i]
        if injective:
            allowed &= full ^ (1 << i)
        supports.append(allowed)
    return tuple(supports)


@lru_cache(maxsize=64)
def dag_bounds(graph):
    if not graph.directed:
        return None
    adjacency = graph.adjacency
    incoming = [0] * graph.nvertices
    for row in adjacency:
        for v in row:
            incoming[v] += 1
    ready = [v for v, d in enumerate(incoming) if not d]
    order = []
    while ready:
        u = ready.pop()
        order.append(u)
        for v in adjacency[u]:
            incoming[v] -= 1
            if not incoming[v]:
                ready.append(v)
    if len(order) != graph.nvertices:
        return None
    before = [0] * graph.nvertices
    after = [0] * graph.nvertices
    for u in order:
        for v in adjacency[u]:
            before[v] = max(before[v], before[u] + 1)
    for u in reversed(order):
        after[u] = max((after[v] + 1 for v in adjacency[u]), default=0)
    return tuple(before), tuple(after)


def initial_domains(p):
    n, h = p.pattern.nvertices, p.host.nvertices
    if p.injective and n > h:
        return (0,) * n
    domains = ((1 << h) - 1,) * n
    target = dag_bounds(p.host)
    if target is not None:
        source = dag_bounds(p.pattern)
        if source is None:
            return (0,) * n  # A directed cycle cannot map into a DAG.
        return tuple(
            sum(
                1 << a
                for a in range(h)
                if target[0][a] >= source[0][v] and target[1][a] >= source[1][v]
            )
            for v in range(n)
        )
    return domains


def _engine(p):
    tags = relation_tags(p, include_injectivity=False)
    relations = {tag: support_rows(p, tag) for _, _, tag in tags}
    h = p.host.nvertices
    reverse_relations = {
        tag: tuple(
            sum(1 << a for a in range(h) if forward[a] & (1 << b)) for b in range(h)
        )
        for tag, forward in relations.items()
    }
    pairs = []
    for i, j, tag in tags:
        if p.injective and not p.induced and not any(tag[:2]):
            continue  # The global matching filter already enforces inequality.
        forward = relations[tag]
        h = p.host.nvertices
        reverse = reverse_relations[tag]
        pairs.append((i, j, forward, reverse))

    def residual(domains):
        domains = list(domains)
        while True:
            if any(not d for d in domains):
                return None
            previous = tuple(domains)
            for i, j, forward, reverse in pairs:
                for v, other, rows in ((i, j, forward), (j, i, reverse)):
                    keep = 0
                    choices = domains[v]
                    while choices:
                        bit = choices & -choices
                        choices ^= bit
                        if rows[bit.bit_length() - 1] & domains[other]:
                            keep |= bit
                    domains[v] = keep
            if p.injective:
                matched = supported_domains(domains)
                if matched is None:
                    return None
                domains = list(matched)
            if tuple(domains) == previous:
                return tuple(domains)

    return pairs, residual


def independent_domains(domains, pairs, injective):
    for i, j, forward, _ in pairs:
        for a in _values(domains[i]):
            if domains[j] & ~forward[a]:
                return False
    if injective:
        union = 0
        for d in domains:
            if union & d:
                return False
            union |= d
    return True


def _values(mask):
    while mask:
        bit = mask & -mask
        mask ^= bit
        yield bit.bit_length() - 1


def clique_view(p):
    n = p.pattern.nvertices
    complete = n * (n - 1) // (1 if p.pattern.directed else 2)
    if n < 2 or len(p.pattern.edges) != complete:
        return None
    out = tuple(sum(1 << v for v in row) for row in p.host.adjacency)
    if not p.host.directed:
        return out
    return tuple(
        mask & sum(1 << j for j, row in enumerate(out) if row & (1 << i))
        for i, mask in enumerate(out)
    )


def models(p):
    n, h = p.pattern.nvertices, p.host.nvertices
    if not p.pattern.edges and (not p.induced or not p.host.edges):
        if p.injective:
            yield from permutations(range(h), n)
        else:
            yield from product(range(h), repeat=n)
        return
    clique = clique_view(p)
    if clique is not None:
        from .clique_counts import sets

        for vertices in sets(clique, n):
            yield from permutations(vertices)
        return
    from .cycle_maps import spanning_order, spanning_models

    order = spanning_order(p)
    if order is not None:
        yield from spanning_models(p, order)
        return
    pairs, residual = _engine(p)
    degree = [0] * n
    for i, j, *_ in pairs:
        degree[i] += 1
        degree[j] += 1

    stack = [initial_domains(p)]
    while stack:
        domains = stack.pop()
        domains = residual(domains)
        if domains is None:
            continue
        if independent_domains(domains, pairs, p.injective):
            yield from product(*(_values(d) for d in domains))
            continue
        free = [v for v, d in enumerate(domains) if d.bit_count() > 1]
        if not free:
            yield tuple(d.bit_length() - 1 for d in domains)
            continue
        v = min(free, key=lambda v: (domains[v].bit_count(), -degree[v], v))
        for a in reversed(tuple(_values(domains[v]))):
            child = list(domains)
            child[v] = 1 << a
            stack.append(tuple(child))


def count(p):
    n, h = p.pattern.nvertices, p.host.nvertices
    if p.injective and n > h:
        return 0
    if not p.pattern.edges and (not p.induced or not p.host.edges):
        return perm(h, n) if p.injective else h**n
    clique = clique_view(p)
    if clique is not None:
        from .clique_counts import count as clique_count

        return factorial(n) * clique_count(clique, n)
    from .cycle_maps import count as cycle_count

    result = cycle_count(p)
    if result is not None:
        return result
    pairs, residual = _engine(p)

    @lru_cache(None)
    def visit(domains):
        domains = residual(domains)
        if domains is None:
            return 0
        if independent_domains(domains, pairs, p.injective):
            return prod(d.bit_count() for d in domains)
        free = [v for v, d in enumerate(domains) if d.bit_count() > 1]
        if not free:
            return 1
        v = min(free, key=lambda v: (domains[v].bit_count(), v))
        total = 0
        for a in _values(domains[v]):
            child = list(domains)
            child[v] = 1 << a
            total += visit(tuple(child))
        return total

    return visit(initial_domains(p))
