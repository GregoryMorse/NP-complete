"""Iterative native obstruction extraction, independent of checker DSU/Kahn."""


def adjacency(p, active):
    n = p.graph.nvertices
    result = [[] for _ in range(n)]
    for j, (a, b) in enumerate(p.graph.edges):
        present = (
            bool(active & (1 << j))
            if p.arcs
            else bool(active & (1 << a) and active & (1 << b))
        )
        if present:
            result[a].append((b, j))
            if not p.graph.directed:
                result[b].append((a, j))
    return result


def cycle(p, active):
    adj = adjacency(p, active)
    if p.kind == "odd-cycle-transversal":
        return odd_cycle(adj)
    colors = [0] * len(adj)
    for start in range(len(adj)):
        if colors[start]:
            continue
        path = [start]
        positions = {start: 0}
        arc_path = []
        colors[start] = 1
        stack = [(start, iter(adj[start]), -1)]
        while stack:
            v, iterator, parent = stack[-1]
            edge = next(iterator, None)
            if edge is None:
                colors[v] = 2
                stack.pop()
                positions.pop(v)
                path.pop()
                if arc_path:
                    arc_path.pop()
                continue
            w, arc = edge
            if not p.graph.directed and w == parent:
                continue
            if colors[w] == 0:
                colors[w] = 1
                positions[w] = len(path)
                path.append(w)
                arc_path.append(arc)
                stack.append((w, iter(adj[w]), v))
            elif colors[w] == 1:
                offset = positions[w]
                return (
                    tuple(arc_path[offset:] + [arc]) if p.arcs else tuple(path[offset:])
                )
    return ()


def odd_cycle(adj):
    colors = {}
    parent = {}
    for start in range(len(adj)):
        if start in colors:
            continue
        colors[start] = 0
        parent[start] = None
        queue = [start]
        for a in queue:
            for b, _ in adj[a]:
                if b not in colors:
                    colors[b] = 1 - colors[a]
                    parent[b] = a
                    queue.append(b)
                elif colors[b] == colors[a]:
                    first = []
                    v = a
                    while v is not None:
                        first.append(v)
                        v = parent[v]
                    positions = {v: i for i, v in enumerate(first)}
                    second = []
                    v = b
                    while v not in positions:
                        second.append(v)
                        v = parent[v]
                    return tuple(first[: positions[v] + 1] + list(reversed(second)))
    return ()


def strongly_connected(n, edges):
    outgoing = [[] for _ in range(n)]
    incoming = [[] for _ in range(n)]
    for a, b in edges:
        outgoing[a].append(b)
        incoming[b].append(a)
    seen = set()
    order = []
    for start in range(n):
        if start in seen:
            continue
        seen.add(start)
        stack = [(start, iter(outgoing[start]))]
        while stack:
            a, it = stack[-1]
            b = next(it, None)
            if b is None:
                stack.pop()
                order.append(a)
            elif b not in seen:
                seen.add(b)
                stack.append((b, iter(outgoing[b])))
    seen.clear()
    result = []
    for start in reversed(order):
        if start in seen:
            continue
        group = []
        stack = [start]
        seen.add(start)
        while stack:
            a = stack.pop()
            group.append(a)
            for b in incoming[a]:
                if b not in seen:
                    seen.add(b)
                    stack.append(b)
        result.append(tuple(group))
    return tuple(result)


def variable_components(p):
    if p.graph.directed:
        groups = strongly_connected(p.graph.nvertices, p.graph.edges)
        if p.arcs:
            owner = {v: i for i, group in enumerate(groups) for v in group}
            masks = [0] * len(groups)
            free = 0
            for j, (a, b) in enumerate(p.graph.edges):
                if owner[a] == owner[b]:
                    masks[owner[a]] |= 1 << j
                else:
                    free |= 1 << j
            return tuple(mask for mask in masks if mask) + ((free,) if free else ())
        return tuple(sum(1 << v for v in group) for group in groups)
    adj = p.graph.adjacency
    seen = set()
    result = []
    for start in range(p.graph.nvertices):
        if start in seen:
            continue
        group = []
        stack = [start]
        seen.add(start)
        while stack:
            a = stack.pop()
            group.append(a)
            for b in adj[a]:
                if b not in seen:
                    seen.add(b)
                    stack.append(b)
        result.append(sum(1 << v for v in group))
    return tuple(result)
