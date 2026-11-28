"""Finite simple graphs and canonical Hamiltonian-cycle witnesses."""

from dataclasses import dataclass
from itertools import permutations
from typing import Iterator


@dataclass(frozen=True)
class GraphSize:
    vertices: int
    edges: int


@dataclass(frozen=True)
class Graph:
    nvertices: int
    edges: tuple[tuple[int, int], ...]
    directed: bool = True

    def __post_init__(self):
        if type(self.nvertices) is not int or self.nvertices < 0:
            raise ValueError("nonnegative integer vertex count required")
        if type(self.directed) is not bool:
            raise ValueError("directed must be Boolean")
        edges = set()
        for u, v in self.edges:
            if any(type(x) is not int or not 0 <= x < self.nvertices for x in (u, v)) or u == v:
                raise ValueError("simple graph edges require distinct vertices in 0..v-1")
            edges.add((u, v) if self.directed or u < v else (v, u))
        object.__setattr__(self, "edges", tuple(sorted(edges)))

    @property
    def size(self):
        return GraphSize(self.nvertices, len(self.edges))

    @property
    def parameters(self):
        return {"n_v": self.nvertices, "m_a" if self.directed else "m_e": len(self.edges),
                "directed": self.directed, "vertex_id_bits": max(1, (self.nvertices - 1).bit_length()),
                "loops": False, "parallel_edges": False,
                "cycle_rotation": "quotiented", "cycle_reversal": "retained" if self.directed else "quotiented"}

    @property
    def adjacency(self):
        result = [set() for _ in range(self.nvertices)]
        for u, v in self.edges:
            result[u].add(v)
            if not self.directed:
                result[v].add(u)
        return tuple(tuple(sorted(neighbors)) for neighbors in result)

    def accepts(self, cycle: tuple[int, ...]) -> bool:
        n = self.nvertices
        if n < (2 if self.directed else 3) or len(cycle) != n:
            return False
        if any(type(u) is not int for u in cycle) or set(cycle) != set(range(n)) or cycle[0] != 0:
            return False
        if not self.directed and cycle[1] > cycle[-1]:
            return False
        adjacency = self.adjacency
        return all(cycle[(i + 1) % n] in adjacency[u] for i, u in enumerate(cycle))


def canonical_cycle(cycle, *, directed=True):
    cycle = tuple(cycle)
    if not cycle:
        return cycle
    index = cycle.index(min(cycle))
    forward = cycle[index:] + cycle[:index]
    reverse = (forward[0],) + forward[:0:-1]
    return forward if directed else min(forward, reverse)


def brute_cycles(graph: Graph, *, max_vertices=10) -> Iterator[tuple[int, ...]]:
    """Independent permutation oracle; explicit factorial-size cap."""
    n = graph.nvertices
    if n > max_vertices:
        raise ValueError("permutation oracle vertex cap exceeded")
    if n < (2 if graph.directed else 3):
        return
    edge_set = set(graph.edges)
    for tail in permutations(range(1, n)):
        cycle = (0,) + tail
        if not graph.directed and cycle[1] > cycle[-1]:
            continue
        pairs = [(cycle[i], cycle[(i + 1) % n]) for i in range(n)]
        if all((u, v) in edge_set if graph.directed else (min(u, v), max(u, v)) in edge_set
               for u, v in pairs):
            yield cycle


def dfs_cycles(graph: Graph, *, reachability=True, connectivity=True) -> Iterator[tuple[int, ...]]:
    """Deterministic native DFS with residual in/out feasibility; no SAT calls.

    Fix root 0, reject closed proper subtours by the visited mask. An explicit
    stack avoids Python recursion limits on gadget graphs.
    """
    n = graph.nvertices
    if n < (2 if graph.directed else 3):
        return
    if connectivity and n>=3:
        from .rubin import underlying_connectivity
        cuts,components = underlying_connectivity(graph)
        if cuts or components != 1:
            return
    adjacency = graph.adjacency
    successors = [sum(1 << v for v in neighbors) for neighbors in adjacency]
    predecessors = [0] * n
    for u, neighbors in enumerate(adjacency):
        for v in neighbors:
            predecessors[v] |= 1 << u
    if any(not successors[u] or not predecessors[u] for u in range(n)):
        return
    full = (1 << n) - 1

    def viable(last, remaining):
        sources = remaining | (1 << last)
        destinations = remaining | 1
        # All unvisited vertices still need both a predecessor and successor.
        bits = remaining
        while bits:
            bit = bits & -bits
            u = bit.bit_length() - 1
            bits ^= bit
            if not (predecessors[u] & sources) or not (successors[u] & destinations):
                return False
        if not predecessors[0] & sources:
            return False
        if reachability:
            # Rubin F7/F8: internal visited vertices cannot be reused.
            if _reachable(successors,last,remaining | (1 << last)) & remaining != remaining:
                return False
            if _reachable(predecessors,0,remaining | 1) & remaining != remaining:
                return False
        return True

    path = [0]
    visited = 1
    stack = [iter(adjacency[0])]
    while stack:
        try:
            vertex = next(stack[-1])
        except StopIteration:
            stack.pop()
            visited ^= 1 << path.pop()
            continue
        bit = 1 << vertex
        if visited & bit:
            continue
        remaining = full ^ (visited | bit)
        if not remaining:
            if successors[vertex] & 1 and (graph.directed or path[1] < vertex):
                yield tuple(path + [vertex])
            continue
        if not (successors[vertex] & remaining) or not viable(vertex, remaining):
            continue
        path.append(vertex)
        visited |= bit
        stack.append(iter(tuple(v for v in adjacency[vertex] if remaining & (1 << v))))


def _reachable(adjacency_masks,start,allowed):
    reached,frontier = 1 << start,1 << start
    while frontier:
        following = 0
        for vertex in _bits(frontier):
            following |= adjacency_masks[vertex]
        frontier = following & allowed & ~reached
        reached |= frontier
    return reached


def count_cycles(graph: Graph) -> int:
    return sum(1 for _ in cycles(graph))


def cycles(graph: Graph, *, required_arcs=(), forbidden_arcs=(),
           required_edges=(), forbidden_edges=()) -> Iterator[tuple[int, ...]]:
    """Native degree propagation, reversible branch copies, and subtour cuts.

    A selected arc commits one successor and predecessor. Selected components
    are directed paths; forbid tail->head until a path spans all vertices.
    This solver uses only graph adjacency, never reduction metadata or SAT.
    """
    n = graph.nvertices
    required_arcs, forbidden_arcs = tuple(required_arcs), tuple(forbidden_arcs)
    required_edges, forbidden_edges = tuple(required_edges), tuple(forbidden_edges)
    if (required_arcs or forbidden_arcs) and not graph.directed:
        raise ValueError("arc constraints require a directed graph")
    if (required_edges or forbidden_edges) and graph.directed:
        raise ValueError("edge constraints require an undirected graph")
    for u, v in required_arcs + forbidden_arcs + required_edges + forbidden_edges:
        if any(type(x) is not int or not 0 <= x < n for x in (u, v)) or u == v:
            raise ValueError("arc constraint endpoints must be distinct valid vertices")
    if n < (2 if graph.directed else 3):
        return
    if not graph.directed:
        yield from _undirected_cycles(graph,required_edges,forbidden_edges)
        return
    out = [sum(1 << v for v in neighbors) for neighbors in graph.adjacency]
    incoming = [0] * n
    for u, mask in enumerate(out):
        for v in _bits(mask):
            incoming[v] |= 1 << u
    for u, v in forbidden_arcs:
        out[u] &= ~(1 << v)
        incoming[v] &= ~(1 << u)
    for u, v in required_arcs:
        if not out[u] & (1 << v):
            return
        for other in _bits(out[u] & ~(1 << v)):
            incoming[other] &= ~(1 << u)
        out[u] = 1 << v
        for other in _bits(incoming[v] & ~(1 << u)):
            out[other] &= ~(1 << v)
        incoming[v] = 1 << u
    if any(not mask for mask in out + incoming):
        return
    # out, in, chosen successor, chosen predecessor, parent, size, head, tail
    initial = (out, incoming, [-1]*n, [-1]*n, list(range(n)), [1]*n,
               list(range(n)), list(range(n)))
    stack = [(initial, [(0, u) for u in range(n)] + [(1, u) for u in range(n)])]
    while stack:
        state, pending = stack.pop()
        out, incoming, successor, predecessor, parent, size, head, tail = state

        def find(u):
            while parent[u] != u:
                u = parent[u]
            return u

        def remove(u, v):
            if out[u] & (1 << v):
                out[u] &= ~(1 << v)
                incoming[v] &= ~(1 << u)
                pending.extend(((0, u), (1, v)))
            return bool(out[u] and incoming[v])

        def force(u, v):
            if successor[u] != -1:
                return successor[u] == v
            if predecessor[v] != -1 or not (out[u] & (1 << v)):
                return False
            left, right = find(u), find(v)
            if left == right and size[left] != n:
                return False
            old_out, old_in = out[u], incoming[v]
            successor[u], predecessor[v] = v, u
            for other in _bits(old_out & ~(1 << v)):
                if not remove(u, other):
                    return False
            for other in _bits(old_in & ~(1 << u)):
                if not remove(other, v):
                    return False
            if left != right:
                parent[right] = left
                size[left] += size[right]
                tail[left] = tail[right]
                if size[left] < n and not remove(tail[left], head[left]):
                    return False
            return True

        feasible = True
        while pending and feasible:
            direction, u = pending.pop()
            mask = incoming[u] if direction else out[u]
            if not mask:
                feasible = False
            elif mask & (mask - 1) == 0:
                v = mask.bit_length() - 1
                feasible = force(v, u) if direction else force(u, v)
        if not feasible:
            continue
        unassigned = [u for u in range(n) if successor[u] == -1]
        if not unassigned:
            path = [0]
            for _ in range(n - 1):
                path.append(successor[path[-1]])
            if successor[path[-1]] == 0 and len(set(path)) == n:
                if graph.directed or path[1] < path[-1]:
                    yield tuple(path)
            continue
        u = min(unassigned, key=lambda v: (out[v].bit_count(), v))
        for v in reversed(tuple(_bits(out[u]))):
            child = tuple(values.copy() for values in state)
            for other in tuple(_bits(child[0][u] & ~(1 << v))):
                child[0][u] &= ~(1 << other)
                child[1][other] &= ~(1 << u)
            # Queue all affected columns, plus the chosen row.
            queue = [(0, u)] + [(1, w) for w in _bits(out[u])]
            stack.append((child, queue))


def _undirected_cycles(graph,required_edges=(),forbidden_edges=()):
    """Native unoriented edge search: force degree two and maintain paths.

    Edge include/exclude branches are disjoint. Forced degree-two paths need
    no speculative orientation choices; choose orientation once at output.
    """
    n = graph.nvertices
    available = [sum(1 << v for v in row) for row in graph.adjacency]
    for u,v in forbidden_edges:
        available[u] &= ~(1 << v)
        available[v] &= ~(1 << u)
    # available, selected, selected degree, parent, size, two path endpoints
    initial = (available, [0]*n, [0]*n, list(range(n)), [1]*n,
               list(range(n)), list(range(n)))
    stack = [(initial, list(range(n)), list(required_edges))]
    while stack:
        state, pending, forced = stack.pop()
        available, selected, degree, parent, size, head, tail = state

        def find(u):
            while parent[u] != u:
                u = parent[u]
            return u

        def remove(u,v):
            if available[u] & (1 << v):
                available[u] &= ~(1 << v)
                available[v] &= ~(1 << u)
                pending.extend((u,v))

        def force(u,v):
            if selected[u] & (1 << v):
                return True
            if degree[u] == 2 or degree[v] == 2 or not available[u] & (1 << v):
                return False
            left,right = find(u),find(v)
            if left == right and size[left] < n:
                return False
            other_u = tail[left] if head[left] == u else head[left]
            other_v = tail[right] if head[right] == v else head[right]
            remove(u,v)
            selected[u] |= 1 << v
            selected[v] |= 1 << u
            degree[u] += 1
            degree[v] += 1
            if left != right:
                parent[right] = left
                size[left] += size[right]
                head[left],tail[left] = other_u,other_v
                if size[left] < n:
                    remove(other_u,other_v)
            for vertex in (u,v):
                if degree[vertex] == 2:
                    for neighbor in tuple(_bits(available[vertex])):
                        remove(vertex,neighbor)
            return True

        feasible = True
        while (forced or pending) and feasible:
            if forced:
                feasible = force(*forced.pop())
                continue
            u = pending.pop()
            need = 2-degree[u]
            count = available[u].bit_count()
            if count < need:
                feasible = False
            elif need and count == need:
                forced.extend((u,v) for v in _bits(available[u]))
        if not feasible:
            continue
        unassigned = [u for u in range(n) if degree[u] < 2]
        if not unassigned:
            path = [0]
            previous,current = 0,next(_bits(selected[0]))
            while current != 0 and len(path) <= n:
                path.append(current)
                next_vertex = next(v for v in _bits(selected[current]) if v != previous)
                previous,current = current,next_vertex
            if len(path) != n or current != 0:
                raise AssertionError("undirected path-component invariant failed")
            yield tuple(path)
            continue
        u = min(unassigned,key=lambda x:(available[x].bit_count(),x))
        v = next(_bits(available[u]))
        excluded = tuple(values.copy() for values in state)
        excluded[0][u] &= ~(1 << v)
        excluded[0][v] &= ~(1 << u)
        stack.append((excluded,[u,v],[]))
        included = tuple(values.copy() for values in state)
        stack.append((included,[],[(u,v)]))


def _bits(mask):
    while mask:
        bit = mask & -mask
        mask ^= bit
        yield bit.bit_length() - 1
