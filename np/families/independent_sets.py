"""Shared conflict-bitset search and exact cardinality polynomials."""

from math import comb


def indices(mask):
    while mask:
        bit = mask & -mask
        mask ^= bit
        yield bit.bit_length() - 1


def components(adj, mask):
    groups = []
    while mask:
        seed = mask & -mask
        group, fringe = seed, seed
        while fringe:
            neighbors = 0
            for i in indices(fringe):
                neighbors |= adj[i]
            fringe = neighbors & mask & ~group
            group |= fringe
        mask &= ~group
        groups.append(group)
    return tuple(groups)


def clique_partition(adj, mask):
    """Partition conflicts into cliques: at most one choice per class."""
    classes = []
    for i in indices(mask):
        for j, group in enumerate(classes):
            if group & ~adj[i] == 0:
                classes[j] |= 1 << i
                break
        else:
            classes.append(1 << i)
    return tuple(classes)


def color_bound(adj, mask):
    return len(clique_partition(adj, mask))


def models(adj, need=0):
    adj = tuple(adj)
    n = len(adj)
    stack = [((1 << n) - 1, 0, need)]
    while stack:
        mask, chosen, remaining = stack.pop()
        if mask.bit_count() < remaining:
            continue
        if remaining > 1 and color_bound(adj, mask) < remaining:
            continue
        if not mask:
            yield tuple(bool(chosen & (1 << i)) for i in range(n))
            continue
        i = max(indices(mask), key=lambda i: (adj[i] & mask).bit_count())
        bit = 1 << i
        stack.append((mask & ~bit & ~adj[i], chosen | bit, remaining - 1))
        stack.append((mask ^ bit, chosen, remaining))


def multiply(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                result[i + j] += x * y
    return tuple(result)


def cardinality_polynomial(adj):
    """Coefficient j counts independent subsets of size j; no recursion limit."""
    adj = tuple(adj)
    full = (1 << len(adj)) - 1
    cache = {0: (1,)}
    actions = {}
    stack = [full]
    while stack:
        mask = stack[-1]
        if mask in cache:
            stack.pop()
            continue
        if mask not in actions:
            vertices = tuple(indices(mask))
            if all(not (adj[i] & mask) for i in vertices):
                cache[mask] = tuple(
                    comb(len(vertices), j) for j in range(len(vertices) + 1)
                )
                continue
            if all(adj[i] & mask == mask ^ (1 << i) for i in vertices):
                cache[mask] = (1, len(vertices))
                continue
            groups = components(adj, mask)
            if len(groups) > 1:
                actions[mask] = ("product", groups)
            else:
                i = max(vertices, key=lambda i: (adj[i] & mask).bit_count())
                actions[mask] = (
                    "branch",
                    (mask & ~(1 << i), mask & ~(1 << i) & ~adj[i]),
                )
        action, deps = actions[mask]
        missing = tuple(d for d in deps if d not in cache)
        if missing:
            stack.extend(missing)
            continue
        if action == "product":
            result = (1,)
            for d in deps:
                result = multiply(result, cache[d])
        else:
            a, b = (cache[d] for d in deps)
            result = [0] * max(len(a), len(b) + 1)
            for j, x in enumerate(a):
                result[j] += x
            for j, x in enumerate(b):
                result[j + 1] += x
            result = tuple(result)
        cache[mask] = result
    return cache[full]


def count(adj, need=0):
    if need > len(adj):
        return 0
    return sum(cardinality_polynomial(adj)[max(0, need) :])


class BoundedCounter:
    """Memoized tail counts with clique bounds; avoids unneeded coefficients."""

    def __init__(self, adj):
        self.adj = tuple(adj)
        self.full = (1 << len(adj)) - 1
        self.cache = {}
        self.actions = {}
        self.bounds = {}

    def bound(self, mask):
        if mask not in self.bounds:
            self.bounds[mask] = color_bound(self.adj, mask)
        return self.bounds[mask]

    def count(self, need):
        initial = (self.full, max(0, need))
        stack = [initial]
        while stack:
            state = stack[-1]
            if state in self.cache:
                stack.pop()
                continue
            mask, remaining = state
            n = mask.bit_count()
            if n < remaining or self.bound(mask) < remaining:
                self.cache[state] = 0
                continue
            vertices = tuple(indices(mask))
            if all(not (self.adj[i] & mask) for i in vertices):
                self.cache[state] = sum(comb(n, j) for j in range(remaining, n + 1))
                continue
            if all(self.adj[i] & mask == mask ^ (1 << i) for i in vertices):
                self.cache[state] = n + int(remaining == 0)
                continue
            if state not in self.actions:
                groups = components(self.adj, mask)
                clique_groups = (
                    tuple(
                        group
                        for group in groups
                        if all(
                            self.adj[i] & group == group ^ (1 << i)
                            for i in indices(group)
                        )
                    )
                    if len(groups) > 1
                    else ()
                )
                if clique_groups:
                    remainder = mask
                    poly = (1,)
                    for group in clique_groups:
                        remainder &= ~group
                        poly = multiply(poly, (1, group.bit_count()))
                    self.actions[state] = tuple(
                        ((remainder, max(0, remaining - j)), value)
                        for j, value in enumerate(poly)
                        if value
                    )
                else:
                    i = max(vertices, key=lambda i: (self.adj[i] & mask).bit_count())
                    self.actions[state] = (
                        ((mask & ~(1 << i), remaining), 1),
                        ((mask & ~(1 << i) & ~self.adj[i], max(0, remaining - 1)), 1),
                    )
            missing = tuple(
                child
                for child, weight in self.actions[state]
                if child not in self.cache
            )
            if missing:
                stack.extend(missing)
            else:
                self.cache[state] = sum(
                    weight * self.cache[child] for child, weight in self.actions[state]
                )
        return self.cache[initial]
