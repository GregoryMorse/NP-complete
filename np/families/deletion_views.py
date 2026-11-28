"""Checked graph-only cover views; optional deletion slots retain multiplicity."""

from dataclasses import dataclass
from itertools import combinations
from math import comb
from . import independent_sets


@dataclass(frozen=True)
class CoverView:
    slots: int
    original: tuple
    edges: tuple

    @property
    def free(self):
        original = set(self.original)
        return tuple(v for v in range(self.slots) if v not in original)

    @property
    def conflicts(self):
        adj = [0] * len(self.original)
        for a, b in self.edges:
            adj[a] |= 1 << b
            adj[b] |= 1 << a
        return tuple(adj)

    def count(self, budget):
        if budget < 0:
            return 0
        n = len(self.original)
        free = len(self.free)
        counter = independent_sets.BoundedCounter(self.conflicts)
        upper = counter.bound(counter.full)
        cumulative = []
        value = 0
        for j in range(min(free, budget) + 1):
            value += comb(free, j)
            cumulative.append(value)
        total = 0
        for kept in range(max(0, n - budget), upper + 1):
            exact = counter.count(kept) - counter.count(kept + 1)
            if exact:
                total += exact * cumulative[min(free, budget - (n - kept))]
        return total

    def models(self, budget):
        free = self.free
        for kept in independent_sets.models(
            self.conflicts, len(self.original) - budget
        ):
            selected = {v for v, b in zip(self.original, kept) if not b}
            for size in range(min(len(free), budget - len(selected)) + 1):
                for extra in combinations(free, size):
                    chosen = selected | set(extra)
                    yield tuple(i in chosen for i in range(self.slots))


def bidirected(p):
    if p.kind != "directed-feedback-vertex-set":
        return None
    edges = set(p.graph.edges)
    if any((b, a) not in edges for a, b in edges):
        return None
    return CoverView(
        p.slots, tuple(range(p.slots)), tuple((a, b) for a, b in sorted(edges) if a < b)
    )


def _protected_cover(p, original, bundles):
    width = min(bundles.values())
    if width == 0:
        return None
    view = CoverView(p.slots, original, tuple(bundles))
    if width > p.threshold:
        return view
    n = len(original)
    conflicts = view.conflicts
    partition = independent_sets.clique_partition(conflicts, (1 << n) - 1)
    lower = n - len(partition)
    if lower < p.threshold:
        return None
    if lower > p.threshold or width >= 2:
        return view

    blocks = [0] * n
    for block in partition:
        for vertex in independent_sets.indices(block):
            blocks[vertex] = block
    # In the equality case every clique keeps one or two vertices and
    # all cross-clique edges are covered. Check every weak internal pair.
    for (a, b), copies in bundles.items():
        if copies > 1 or blocks[a] != blocks[b]:
            continue
        neighbors = conflicts[a] | conflicts[b]
        if not any(block != blocks[a] and block & ~neighbors == 0 for block in partition):
            return None
    return view


def fan(p):
    if (
        p.kind not in ("feedback-vertex-set", "odd-cycle-transversal")
        or p.threshold < 1
    ):
        return None
    adj = p.graph.adjacency
    original = []
    for v, row in enumerate(adj):
        if len(row) != 2:
            original.append(v)
            continue
        a, b = row
        # With one satellite on a pendant edge, the leaf and its satellite
        # share the same two neighbors after exchanging their own labels.
        twin_a = v < a and len(adj[a]) == 2 and b in adj[a]
        twin_b = v < b and len(adj[b]) == 2 and a in adj[b]
        if twin_a or twin_b:
            original.append(v)
    original = tuple(original)
    if any(len(adj[v]) == 1 for v in original):
        return None
    indices = {v: i for i, v in enumerate(original)}
    base = tuple((a, b) for a, b in p.graph.edges if a in indices and b in indices)
    counts = {edge: 0 for edge in base}
    for v, row in enumerate(adj):
        if v in indices:
            continue
        if len(row) != 2 or any(a not in indices for a in row):
            return None
        edge = tuple(sorted(row))
        if edge not in counts:
            return None
        counts[edge] += 1
    if not counts:
        return None
    bundles = {(indices[a], indices[b]): counts[a, b] for a, b in base}
    return _protected_cover(p, original, bundles)


def ports(p):
    if not p.arcs or p.threshold < 1:
        return None
    n = p.graph.nvertices
    incoming = [[] for _ in range(n)]
    outgoing = [[] for _ in range(n)]
    lookup = {edge: j for j, edge in enumerate(p.graph.edges)}
    for a, b in p.graph.edges:
        outgoing[a].append(b)
        incoming[b].append(a)
    # A source port has its unique internal successor. Isolated base vertices
    # are represented by an isolated internal arc and remain counted choices.
    pairs = []
    used = set()
    for a in range(n):
        if len(outgoing[a]) != 1 or len(incoming[a]) == 1:
            continue
        b = outgoing[a][0]
        if len(incoming[b]) != 1 or len(outgoing[b]) == 1:
            return None
        if a in used or b in used:
            return None
        pairs.append((a, b))
        used.update((a, b))
    if not pairs:
        return None
    # A pendant core pair with one direct connector in each direction has
    # unit degrees. Its three-arc detour returns to the parent pair's in-port.
    for a, b in tuple(pairs):
        for leaf_in in outgoing[b]:
            if (
                leaf_in in used
                or len(incoming[leaf_in]) != 1
                or len(outgoing[leaf_in]) != 1
            ):
                continue
            leaf_out = outgoing[leaf_in][0]
            if leaf_out not in used and len(incoming[leaf_out]) == 1 and outgoing[leaf_out] == [a]:
                pairs.append((leaf_in, leaf_out))
                used.update((leaf_in, leaf_out))
    pairs.sort()
    ins = {a: i for i, (a, b) in enumerate(pairs)}
    outs = {b: i for i, (a, b) in enumerate(pairs)}
    counts = {}
    for v in range(n):
        if v in used:
            continue
        if len(incoming[v]) != 1 or len(outgoing[v]) != 1:
            return None
        a, b = incoming[v][0], outgoing[v][0]
        if a not in outs or b not in ins or outs[a] == ins[b]:
            return None
        key = (outs[a], ins[b])
        counts[key] = counts.get(key, 0) + 1
    for i, (_, b) in enumerate(pairs):
        for other in outgoing[b]:
            if other not in used:
                continue
            j = ins.get(other)
            if j is None or i == j:
                return None
            key = (i, j)
            counts[key] = counts.get(key, 0) + 1
    if not counts or any((b, a) not in counts for a, b in counts):
        return None
    bundles = {(a, b): min(counts[a, b], counts[b, a]) for a, b in sorted(counts) if a < b}
    return _protected_cover(p, tuple(lookup[pair] for pair in pairs), bundles)


def cover_view(p):
    """Return a checked cover description for the instance's deletion bound."""
    return bidirected(p) or fan(p) or ports(p)
