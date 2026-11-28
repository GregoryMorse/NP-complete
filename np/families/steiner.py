"""Weighted edge-set Steiner trees, retaining nonminimal witnesses."""

from np.graphs import Graph
from dataclasses import dataclass
from np.classic import _bits
from .common import Profile, unsigned


@dataclass(frozen=True)
class SteinerTree(Profile):
    graph: Graph
    weights: tuple
    terminals: tuple
    budget: int
    weight_bits: int
    budget_bits: int

    def __post_init__(self):
        object.__setattr__(self, "terminals", tuple(self.terminals))
        if any(
            type(v) is not int or not 0 <= v < self.graph.nvertices
            for v in self.terminals
        ):
            raise ValueError("invalid terminal")
        object.__setattr__(self, "weights", tuple(self.weights))
        object.__setattr__(self, "terminals", tuple(sorted(set(self.terminals))))
        if self.graph.directed or len(self.weights) != len(self.graph.edges):
            raise ValueError("undirected edge weights required")
        if any(
            type(v) is not int or not 0 <= v < self.graph.nvertices
            for v in self.terminals
        ):
            raise ValueError("invalid terminal")
        unsigned(self.weights, self.weight_bits)
        unsigned((self.budget,), self.budget_bits)

    @property
    def parameters(self):
        return dict(
            n_v=self.graph.nvertices,
            m_e=len(self.graph.edges),
            r=len(self.terminals),
            B=self.budget,
            b_w=self.weight_bits,
            b_B=self.budget_bits,
            integer_payload_bits=len(self.weights) * self.weight_bits
            + self.budget_bits,
            witness_bits=len(self.weights),
            witness="edge_subset_tree",
            zero_edges="one_if_at_most_one_terminal",
        )

    def accepts(self, w):
        if (
            not _bits(w, len(self.weights))
            or sum(a for a, b in zip(self.weights, w) if b) > self.budget
        ):
            return False
        selected = [e for e, b in zip(self.graph.edges, w) if b]
        if not selected:
            return len(self.terminals) <= 1
        active = set(self.terminals) | {v for e in selected for v in e}
        parent = {v: v for v in active}

        def find(v):
            while parent[v] != v:
                v = parent[v]
            return v

        for a, b in selected:
            x, y = find(a), find(b)
            if x == y:
                return False
            parent[x] = y
        return len({find(v) for v in active}) == 1


def exact_cover_view(problem):
    """Check a weighted root/set/element structure from the graph itself.

    The exact budget proves that every feasible edge tree is an exact cover.
    No reduction metadata, original instance or solver answer is consulted.
    """
    terminals = set(problem.terminals)
    if not terminals:
        return None
    u = len(terminals) - 1
    if problem.budget != u * (u + 2):
        return None
    sets = tuple(v for v in range(problem.graph.nvertices) if v not in terminals)
    positions = {v: i for i, v in enumerate(sets)}
    adjacency = [{} for _ in range(problem.graph.nvertices)]
    for edge, weight in zip(problem.graph.edges, problem.weights):
        a, b = edge
        if (a in terminals) == (b in terminals):
            return None
        adjacency[a][b] = weight
        adjacency[b][a] = weight
    for root in sorted(terminals):
        if set(adjacency[root]) != set(sets):
            continue
        elements = tuple(sorted(terminals - {root}))
        indices = {v: i for i, v in enumerate(elements)}
        rows = []
        valid = True
        for v in sets:
            incident = adjacency[v]
            if root not in incident or any(
                w != u + 1 for t, w in incident.items() if t != root
            ):
                valid = False
                break
            row = tuple(indices[t] for t in incident if t != root)
            if incident[root] != len(row):
                valid = False
                break
            rows.append(tuple(sorted(row)))
        if not valid:
            continue
        owners = tuple(
            positions[b if a in terminals else a] for a, b in problem.graph.edges
        )
        return u, tuple(rows), owners
    return None


def cover_network_models(view):
    from np.classic import ExactCover, exact_cover_models

    u, rows, owners = view
    for selected in exact_cover_models(ExactCover(u, rows)):
        yield tuple(selected[j] for j in owners)


def cover_network_count(view):
    from np.classic import ExactCover, count

    u, rows, _ = view
    return count(ExactCover(u, rows))


def steiner_models(p):
    view = exact_cover_view(p)
    if view is not None:
        yield from cover_network_models(view)
        return
    e = len(p.graph.edges)
    n = p.graph.nvertices

    def find(parent, v):
        while parent[v] != v:
            v = parent[v]
        return v

    def visit(i, cost, parent, bits, active):
        if cost > p.budget:
            return
        if i == e:
            if not any(bits):
                if len(p.terminals) <= 1:
                    yield bits
            elif len({find(parent, v) for v in active | set(p.terminals)}) == 1:
                yield bits
            return
        yield from visit(i + 1, cost, parent, bits + (False,), active)
        a, b = p.graph.edges[i]
        x, y = find(parent, a), find(parent, b)
        if x != y:
            changed = parent.copy()
            changed[x] = y
            yield from visit(
                i + 1, cost + p.weights[i], changed, bits + (True,), active | {a, b}
            )

    yield from visit(0, 0, list(range(n)), (), set())
