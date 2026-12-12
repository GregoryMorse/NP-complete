"""Exact graph isomorphism with affine finishes after color refinement."""

from collections import Counter
from dataclasses import dataclass
from itertools import chain, permutations
from math import factorial, prod

from np.graphs import Graph
from np.isomorphism_matchings import matching_finish


@dataclass(frozen=True)
class IsomorphismResult:
    mapping: tuple[int, ...] | None
    solution_count: int | None
    nodes: int
    branches: int
    affine_finishes: int
    largest_affine_cell: int
    matching_finishes: int = 0


def _shared_ids(left, right):
    ids = {}
    return tuple(tuple(ids.setdefault(key, len(ids)) for key in side) for side in (left, right))


def _neighborhoods(graph):
    outgoing = graph.adjacency
    if not graph.directed:
        return (outgoing,)
    incoming = [[] for _ in outgoing]
    for u, row in enumerate(outgoing):
        for v in row:
            incoming[v].append(u)
    return outgoing, incoming


def _refine(neighborhoods, colors):
    def signatures(rows, side):
        return tuple((color, *(tuple(sorted(side[v] for v in direction[u])) for direction in rows))
                     for u, color in enumerate(side))

    while True:
        sizes = Counter(colors[0])
        if sizes != Counter(colors[1]):
            return None
        following = _shared_ids(*(signatures(rows, side) for rows, side in zip(neighborhoods, colors)))
        if len(set(following[0])) == len(sizes):
            if Counter(following[0]) != Counter(following[1]):
                return None
            return following
        colors = following


def _cells(colors):
    cells = [[] for _ in set(colors[0])]
    target = [[] for _ in cells]
    for groups, side in zip((cells, target), colors):
        for vertex, color in enumerate(side):
            groups[color].append(vertex)
    return tuple(tuple(cell) for cell in cells), tuple(tuple(cell) for cell in target)


def _common_colors(mask, colors):
    labels = []
    while mask:
        bit = mask & -mask
        labels.append(colors[bit.bit_length() - 1])
        mask ^= bit
    return tuple(sorted(labels))


def _signature(adjacency, colors, u, v):
    return (adjacency[u] >> v) & 1, _common_colors(adjacency[u] & adjacency[v], colors)


def _row_index(adjacency, colors, vertex, cell, allowed=None):
    index = {}
    for i, other in enumerate(cell):
        key = _signature(adjacency, colors, vertex, other)
        if key in index or (allowed is not None and key not in allowed):
            return None
        index[key] = i
    return index


def _forced_maps(adjacency, colors, target, anchor, keys):
    allowed = set(keys)
    for j, vertex in enumerate(target):
        index = _row_index(adjacency, colors, vertex, target, allowed)
        if index is not None and index[keys[anchor]] == j:
            yield tuple(index[key] for key in keys)


def _pair_profiles(adjacency, cell, colors, ids):
    return tuple(tuple(ids.setdefault(_signature(adjacency, colors, u, v), len(ids)) for v in cell)
                 for u in cell)


def _compose(first, second):
    return tuple(first[i] for i in second)


def _cell_maps(left, right, source, target, colors, limit, separating_rows):
    """Return all local maps in binary coordinates, or None when unavailable."""
    if len(source) == 1:
        return (target,)
    indices = range(len(source))
    if len(source) <= limit:
        candidates = permutations(indices)
    elif separating_rows:
        for i, vertex in enumerate(source):
            index = _row_index(left, colors[0], vertex, source)
            if index is not None:
                candidates = _forced_maps(right, colors[1], target, i, tuple(index))
                break
        else:
            return None
    else:
        return None

    seed = next(candidates, None)
    if seed is None:
        return ()
    ids = {}
    a = _pair_profiles(left, source, colors[0], ids)
    b = _pair_profiles(right, target, colors[1], ids)
    identity = tuple(indices)
    span = [identity]
    seen = {identity}
    basis = []
    first = inverse = None
    for candidate in chain((seed,), candidates):
        relative = None if inverse is None else _compose(inverse, candidate)
        if relative in seen:
            continue  # Products of checked automorphisms already preserve the profile.
        if any(a[i][j] != b[candidate[i]][candidate[j]] for i in indices for j in indices):
            continue
        if first is None:
            first = _compose(target, candidate)
            inverse = tuple(candidate.index(i) for i in indices)
            continue
        if _compose(relative, relative) != identity or any(
            _compose(relative, g) != _compose(g, relative) for g in basis
        ):
            return None
        extra = [_compose(g, relative) for g in span]
        span.extend(extra)
        seen.update(extra)
        basis.append(relative)
    return () if first is None else tuple(_compose(first, g) for g in span)


def _cross_edges(graph, colors, cells):
    position = [0] * graph.nvertices
    for cell in cells:
        for i, vertex in enumerate(cell):
            position[vertex] = i
    blocks = {}
    for u, v in graph.edges:
        i, j = colors[u], colors[v]
        if i == j:
            continue
        forward = i < j
        if not forward:
            i, j, u, v = j, i, v, u
        blocks.setdefault((i, j), []).append((position[u], position[v], forward or not graph.directed))
    return blocks


def _carries_edges(adjacency, edges, left, right):
    for i, j, forward in edges:
        u, v = left[i], right[j]
        if not forward:
            u, v = v, u
        if not adjacency[u] & (1 << v):
            return False
    return True


class _BinarySystem:
    def __init__(self):
        self.rows = {}

    def add(self, mask, value):
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in self.rows:
                self.rows[pivot] = mask, value
                return True
            other, parity = self.rows[pivot]
            mask ^= other
            value ^= parity
        return value == 0

    def solution(self, free=0):
        value = free
        for pivot, (mask, rhs) in sorted(self.rows.items()):
            if ((value & mask).bit_count() & 1) != rhs:
                value |= 1 << pivot
        return value


def _assemble(cells, images, n):
    mapping = [0] * n
    for cell, image in zip(cells, images):
        for u, v in zip(cell, image):
            mapping[u] = v
    return tuple(mapping)


def _affine_finish(graphs, adjacency, colors, cells, targets, limit, separating_rows):
    """Return an exact mapping/count, or None if some class cannot be closed."""
    choices = []
    offsets = []
    dimensions = 0
    for source, target in zip(cells, targets):
        maps = _cell_maps(*adjacency, source, target, colors, limit, separating_rows)
        if maps is None:
            return None
        if not maps:
            return None, 0
        choices.append(maps)
        offsets.append(dimensions)
        dimensions += (len(maps) - 1).bit_length()

    source_edges = _cross_edges(graphs[0], colors[0], cells)
    target_edges = _cross_edges(graphs[1], colors[1], targets)
    if source_edges.keys() != target_edges.keys():
        return None, 0
    system = _BinarySystem()
    for (i, j), edges in source_edges.items():
        # A bijection sending every source edge to a target edge preserves the
        # entire block when the edge counts agree.
        if len(edges) != len(target_edges[i, j]):
            return None, 0
        left, right = choices[i], choices[j]
        digits = (len(left) - 1).bit_length()
        supported = [a | (b << digits) for a, first in enumerate(left) for b, second in enumerate(right)
                     if _carries_edges(adjacency[1], edges, first, second)]
        if not supported:
            return None, 0
        total = len(left) * len(right)
        if len(supported) == total:
            continue

        # Translated support is a subspace. Generate only a basis of the
        # homogeneous equations orthogonal to its differences.
        origin = supported[0]
        differences = _BinarySystem()
        for code in supported[1:]:
            differences.add(origin ^ code, 0)
        for free in range((total - 1).bit_length()):
            if free in differences.rows:
                continue
            normal = differences.solution(1 << free)
            rhs = (normal & origin).bit_count() & 1
            lo = normal & (len(left) - 1)
            hi = normal >> digits
            if not system.add((lo << offsets[i]) | (hi << offsets[j]), rhs):
                return None, 0

    solution = system.solution()
    images = (maps[(solution >> offset) & (len(maps) - 1)] for maps, offset in zip(choices, offsets))
    return _assemble(cells, images, graphs[0].nvertices), 1 << (dimensions - len(system.rows))


def _certified_pair_swap(graph, directions, colors, pair):
    """Try a color-preserving involution that swaps the two target vertices."""
    a, b = pair
    pair_mask = (1 << a) | (1 << b)
    affected = 0
    for masks in directions:
        affected |= masks[a] ^ masks[b]
    affected &= ~pair_mask
    fixed = ~(affected | pair_mask)
    buckets = {}
    while affected:
        bit = affected & -affected
        affected ^= bit
        v = bit.bit_length() - 1
        outside = tuple(masks[v] & fixed for masks in directions)
        left = tuple((masks[v] >> a) & 1 for masks in directions)
        right = tuple((masks[v] >> b) & 1 for masks in directions)
        buckets.setdefault((colors[v], outside, left, right), []).append(v)
    mapping = list(range(graph.nvertices))
    mapping[a], mapping[b] = b, a
    for (color, outside, left, right), vertices in buckets.items():
        partners = buckets.get((color, outside, right, left), ())
        if len(partners) != len(vertices):
            return False
        for u, v in zip(vertices, partners):
            mapping[u] = v
    # Pairing reversed buckets gives a permutation. Edge preservation then
    # also preserves every nonedge.
    adjacency = directions[0]
    return all(adjacency[mapping[u]] & (1 << mapping[v]) for u, v in graph.edges)


def _individualizations(colors, vertex, targets, fresh, weight):
    source = colors[0][:vertex] + (fresh,) + colors[0][vertex + 1:]
    for v in targets:
        target = colors[1][:v] + (fresh,) + colors[1][v + 1:]
        yield (source, target), weight


def solve_isomorphism(
    left, right, *, left_colors=None, right_colors=None, count=False,
    affine_cell_limit=4, separating_rows=True, orbit_pruning=False, matching_propagation=False,
):
    """Find a color-preserving isomorphism and optionally count every labeled map.

    Color identifiers are shared between inputs. The limit caps permutation
    enumeration. Larger cells can use separating signature rows. A zero limit
    disables all affine finishes. Orbit pruning uses checked target
    involutions to merge equivalent branches and weights their counts.
    Matching propagation tries to finish through reversible adjacency blocks.
    """
    if not isinstance(left, Graph) or not isinstance(right, Graph):
        raise ValueError("two simple graphs required")
    if type(affine_cell_limit) is not int or not 0 <= affine_cell_limit <= 6:
        raise ValueError("affine cell limit must be between zero and six")
    graphs = (left, right)
    supplied = (left_colors, right_colors)
    labels = tuple((0,) * g.nvertices if side is None else tuple(side)
                   for g, side in zip(graphs, supplied))
    if any(len(side) != g.nvertices or any(type(c) is not int for c in side)
           for g, side in zip(graphs, labels)):
        raise ValueError("one integer color per vertex required")
    n = left.nvertices
    m = len(left.edges)
    if (n != right.nvertices or left.directed != right.directed or m != len(right.edges)
            or Counter(labels[0]) != Counter(labels[1])):
        return IsomorphismResult(None, 0 if count else None, 0, 0, 0, 0)
    colors = _shared_ids(*labels)
    complete = n * (n - 1) // (1 if left.directed else 2)
    if m in (0, complete):
        cells, targets = _cells(colors)
        total = prod(factorial(len(cell)) for cell in cells) if count else None
        return IsomorphismResult(_assemble(cells, targets, n), total, 1, 0, 0, 0)

    neighborhoods = tuple(_neighborhoods(g) for g in graphs)
    adjacency = tuple(tuple(sum(1 << v for v in row) for row in rows[0]) for rows in neighborhoods)
    directions = (adjacency[1],)
    if orbit_pruning and right.directed:
        directions += (tuple(sum(1 << v for v in row) for row in neighborhoods[1][1]),)
    stack = [iter(((colors, 1),))]
    mapping = None
    total = nodes = branches = finishes = largest = matching_finishes = 0
    while stack:
        state = next(stack[-1], None)
        if state is None:
            stack.pop()
            continue
        nodes += 1
        colors, weight = state
        colors = _refine(neighborhoods, colors)
        if colors is None:
            continue
        cells, targets = _cells(colors)
        maximum = max(map(len, cells))
        if maximum == 1:
            # The final shared neighbor signatures agree for every singleton.
            result = (_assemble(cells, targets, n), 1)
        else:
            result = None
            if matching_propagation:
                result = matching_finish(graphs, neighborhoods, colors, cells, targets)
                matching_finishes += int(result is not None)
            if result is None and affine_cell_limit and (separating_rows or maximum <= affine_cell_limit):
                result = _affine_finish(graphs, adjacency, colors, cells, targets,
                                        affine_cell_limit, separating_rows)
                if result is not None:
                    finishes += 1
                    largest = max(largest, maximum)
        if result is not None:
            witness, ways = result
            total += weight * ways
            if mapping is None and witness is not None:
                mapping = witness
                if not count:
                    break
            continue

        branches += 1
        i = min((i for i, cell in enumerate(cells) if len(cell) > 1), key=lambda i: len(cells[i]))
        images = targets[i]
        if orbit_pruning and len(images) == 2 and _certified_pair_swap(right, directions, colors[1], images):
            images = images[:1]
            weight *= 2
        stack.append(_individualizations(colors, cells[i][0], images, len(cells), weight))
    return IsomorphismResult(mapping, total if count else None, nodes, branches, finishes, largest, matching_finishes)

