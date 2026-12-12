"""Canonization of forests with ordered matching components at their vertices."""

from collections import Counter
from dataclasses import dataclass
from math import factorial, prod


@dataclass(frozen=True, eq=False)
class _State:
    label: int
    order: tuple
    children: tuple
    ways: int


def coupling_forest(size, arcs):
    """Return the underlying undirected forest and its trees, or None."""
    graph = [set() for _ in range(size)]
    for u, v in arcs:
        graph[u].add(v)
        graph[v].add(u)
    unseen = set(range(size))
    trees = []
    while unseen:
        root = unseen.pop()
        tree = [root]
        parent = {root: -1}
        for u in tree:
            for v in graph[u]:
                if v == parent[u]:
                    continue
                if v not in unseen:
                    return None
                unseen.remove(v)
                parent[v] = u
                tree.append(v)
        trees.append(tree)
    return graph, trees


def _centers(graph, tree):
    degrees = {u: len(graph[u]) for u in tree}
    leaves = [u for u in tree if degrees[u] <= 1]
    remaining = len(tree)
    while remaining > 2:
        remaining -= len(leaves)
        following = []
        for u in leaves:
            degrees[u] = 0
            for v in graph[u]:
                if degrees[v] > 0:
                    degrees[v] -= 1
                    if degrees[v] == 1:
                        following.append(v)
        leaves = following
    return leaves


def _message(candidates, parent_number, outgoing, incoming, labels):
    best_key = None
    best_order, best_children, best_count = (), (), 0
    for code, order, number, children, child_codes, count in candidates:
        boundary = (
            tuple(sorted((number[u], parent_number[v]) for u, v in outgoing)),
            tuple(sorted((parent_number[u], number[v]) for u, v in incoming)),
        )
        key = code, boundary, child_codes
        if best_key is None or key < best_key:
            best_key, best_order, best_children, best_count = key, order, children, count
        elif key == best_key:
            best_count += count
    return _State(labels.setdefault(best_key, len(labels)), best_order, best_children, best_count)


def _rooted_tree(graph, arcs, choices, root, labels):
    order = [root]
    parent = {root: -1}
    for u in order:
        for v in graph[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)
    messages = {}
    for u in reversed(order):
        children = graph[u] - {parent[u]}
        candidates = []
        for index, (code, vertices, number) in enumerate(choices[u]):
            states = tuple(sorted((messages[v][index] for v in children), key=lambda state: state.label))
            child_codes = tuple(state.label for state in states)
            ways = prod(state.ways for state in states) * prod(factorial(k) for k in Counter(child_codes).values())
            candidates.append((code, vertices, number, states, child_codes, ways))
        p = parent[u]
        if p < 0:
            return _message(candidates, {}, (), (), labels)
        outgoing, incoming = arcs.get((u, p), ()), arcs.get((p, u), ())
        messages[u] = tuple(_message(candidates, number, outgoing, incoming, labels) for _, _, number in choices[p])
    raise AssertionError("nonempty rooted tree required")


def _forest_types(forest, arcs, orders, labels):
    graph, trees = forest
    choices = tuple(tuple((code, vertices, {u: i for i, u in enumerate(vertices)}) for code, vertices in side)
                    for side in orders)
    types = {}
    for tree in trees:
        rooted = [_rooted_tree(graph, arcs, choices, root, labels) for root in _centers(graph, tree)]
        best = min(rooted, key=lambda state: state.label)
        count = sum(state.ways for state in rooted if state.label == best.label)
        types.setdefault(best.label, []).append(_State(best.label, best.order, best.children, count))
    return types


def forest_transport(forests, arcs, choices):
    """Return a vertex-pair witness and count using shared codes for both inputs."""
    labels = {}
    left, right = (_forest_types(forest, side, orders, labels) for forest, side, orders in zip(forests, arcs, choices))
    if left.keys() != right.keys():
        return None, 0
    pending = []
    total = 1
    for label, sources in left.items():
        targets = right[label]
        if len(sources) != len(targets):
            return None, 0
        total *= factorial(len(targets)) * sources[0].ways ** len(targets)
        pending.extend(zip(sources, targets))
    parts = []
    while pending:
        first, second = pending.pop()
        parts.extend(zip(first.order, second.order))
        pending.extend(zip(first.children, second.children))
    return parts, total

