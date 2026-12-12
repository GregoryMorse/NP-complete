"""Exact isomorphism terminals using reversible matching relations."""

from collections import Counter
from math import factorial

from np.isomorphism_forests import coupling_forest, forest_transport


def _transitions(graph, colors, cells):
    """Label each bijective adjacency block by its two colors and direction."""
    sizes = tuple(map(len, cells))
    blocks = {}
    for u, v in graph.edges:
        i, j = colors[u], colors[v]
        if sizes[i] != sizes[j] or sizes[i] == 1:
            continue
        blocks.setdefault((i, j), []).append((u, v))
        if not graph.directed:
            blocks.setdefault((j, i), []).append((v, u))
    rows = tuple({} for _ in colors)
    for (i, j), edges in blocks.items():
        if len(edges) != sizes[i] or any(len(set(side)) != sizes[i] for side in zip(*edges)):
            continue
        for u, v in edges:
            rows[u][i, j, False] = v
            rows[v][i, j, True] = u
    return rows


def _components(transitions, cells):
    owner = [-1] * len(transitions)
    components = []
    for cell in cells:
        if len(cell) == 1:
            continue
        for u in cell:
            if owner[u] >= 0:
                continue
            index = len(components)
            owner[u] = index
            component = [u]
            for v in component:
                for w in transitions[v].values():
                    if owner[w] < 0:
                        owner[w] = index
                        component.append(w)
            components.append(tuple(component))
    return tuple(components), owner


def _cross_blocks(graph, colors, cells, components, owner):
    """Separate uniform color blocks from actual edges between components."""
    totals = Counter()
    edges = []
    for u, v in graph.edges:
        if min(owner[u], owner[v]) < 0 or owner[u] == owner[v]:
            continue
        i, j = colors[u], colors[v]
        totals[i, j] += 1
        edges.append((u, v))
        if not graph.directed:
            totals[j, i] += 1
            edges.append((v, u))
    sizes = [Counter(colors[u] for u in component) for component in components]
    complete = frozenset((i, j) for (i, j), count in totals.items()
                         if count == len(cells[i]) * len(cells[j]) - sum(size[i] * size[j] for size in sizes))
    arcs = {}
    for u, v in edges:
        if (colors[u], colors[v]) not in complete:
            arcs.setdefault((owner[u], owner[v]), []).append((u, v))
    return totals, complete, arcs


def _component_orders(component, colors, transitions, neighbors):
    """Enumerate the rooted traversal codes and their unique vertex orders."""
    members = set(component)
    histogram = Counter(colors[u] for u in component)
    root_color = min(histogram, key=lambda color: (histogram[color], color))
    internal = {u: tuple(v for v in neighbors[u] if v in members) for u in component}
    for root in component:
        if colors[root] != root_color:
            continue
        order = [root]
        number = {root: 0}
        for u in order:
            for _, v in transitions[u]:
                if v not in number:
                    number[v] = len(order)
                    order.append(v)
        code = tuple((colors[u], tuple(sorted(number[v] for v in internal[u])),
                      tuple((label, number[v]) for label, v in transitions[u])) for u in order)
        yield code, tuple(order)


def _component_code(component, colors, transitions, neighbors):
    best, best_order, ways = None, None, 0
    for code, order in _component_orders(component, colors, transitions, neighbors):
        if best is None or code < best:
            best, best_order, ways = code, order, 1
        elif code == best:
            ways += 1
    return best, best_order, ways


def _component_types(components, colors, steps, neighbors):
    types = {}
    for component in components:
        code, order, count = _component_code(component, colors, steps, neighbors)
        types.setdefault(code, []).append((order, count))
    return types


def matching_finish(graphs, neighborhoods, colors, cells, targets):
    """Close a stable node whose mixed intercomponent blocks form a forest."""
    groups = (cells, targets)
    transitions = tuple(_transitions(g, side, group) for g, side, group in zip(graphs, colors, groups))
    details = tuple(_components(rows, group) for rows, group in zip(transitions, groups))
    left, right = (detail[0] for detail in details)
    if len(left) != len(right):
        return None, 0
    external = tuple(_cross_blocks(g, side, group, *detail)
                     for g, side, group, detail in zip(graphs, colors, groups, details))
    if external[0][:2] != external[1][:2]:
        return None, 0
    arcs = tuple(item[2] for item in external)
    steps = tuple(tuple(tuple(sorted(row.items())) for row in side) for side in transitions)
    mapping = [-1] * len(colors[0])
    for source, target in zip(cells, targets):
        if len(source) == 1:
            mapping[source[0]] = target[0]
    if arcs[0]:
        forests = tuple(coupling_forest(len(components), side) for components, side in zip((left, right), arcs))
        if (forests[0] is None) != (forests[1] is None):
            return None, 0
        if forests[0] is None:
            return None
        orders = tuple(tuple(tuple(_component_orders(component, side, rows, neighbors[0])) for component in components)
                       for components, side, rows, neighbors in zip((left, right), colors, steps, neighborhoods))
        witness, total = forest_transport(forests, arcs, orders)
        if witness is None:
            return None, 0
        for u, v in witness:
            mapping[u] = v
        return tuple(mapping), total
    source_types, target_types = (_component_types(components, side, rows, neighbors[0])
                                  for components, side, rows, neighbors
                                  in zip((left, right), colors, steps, neighborhoods))
    if source_types.keys() != target_types.keys():
        return None, 0

    total = 1
    for code, sources in source_types.items():
        mates = target_types[code]
        if len(sources) != len(mates):
            return None, 0
        # Canonical roots are one orbit, and each rooted map is forced.
        count = sources[0][1]
        total *= factorial(len(mates)) * count ** len(mates)
        for (source, _), (target, _) in zip(sources, mates):
            for u, v in zip(source, target):
                mapping[u] = v
    return tuple(mapping), total
