"""Nested dissection for CNF. Accepts planar primal or bounded-arity incidence graphs.

A separator proposal is checked on the actual graph. The algorithm needs no
embedding. It can succeed on nonplanar graphs too, or raise NoSeparator.
"""
from argparse import ArgumentParser
from collections import deque
from itertools import combinations
from math import isqrt
from pathlib import Path


class NoSeparator(ValueError):
    pass


def components(adj, active):
    unseen = set(active)
    while unseen:
        root = unseen.pop()
        block = {root}
        queue = [root]
        for x in queue:
            for y in adj[x]:
                if y in unseen:
                    unseen.remove(y)
                    queue.append(y)
                    block.add(y)
        yield block


def separator(adj, block):
    """Split a connected block of N vertices into pieces of size at most N/2."""
    n = len(block)
    if n <= 2:
        return set(block)
    # A peripheral root often gives a thin median on long strips.
    root = min(block, key=lambda x:(len(adj[x]), x))
    parent = {root:None}
    layers = [{root}]
    queue = deque([(root,0)])
    while queue:
        x,h = queue.popleft()
        for y in sorted(adj[x] & block):
            if y not in parent:
                parent[y] = x
                if len(layers) == h+1:
                    layers.append(set())
                layers[h+1].add(y)
                queue.append((y,h+1))
    layers.append(set())
    size = 0
    for mid, layer in enumerate(layers):
        size += len(layer)
        if 2*size >= n:
            break
    limit = isqrt(n-1)+1
    low = high = mid
    while len(layers[low]) > limit:
        low -= 1
    while len(layers[high]) > limit:
        high += 1
    rims = layers[low] | layers[high]
    middle = set().union(*layers[low+1:high])

    def balanced(cut):
        return all(2*len(c) <= n for c in components(adj, middle-cut))

    if balanced(set()):
        return rims
    # In the middle band, contract the lower BFS ball to a root.
    # A centroid face of a triangulation gives at most three root paths.
    # Enumerating endpoints avoids computing an embedding or triangulation.
    paths = []
    for x in sorted(middle):
        path = set()
        while x in middle:
            path.add(x)
            x = parent[x]
        paths.append(path)
    for count in (1,2,3):
        for chosen in combinations(paths,count):
            cut = set.union(*chosen)
            if balanced(cut):
                return rims | cut
    raise NoSeparator("no balanced path separator found")


def graph(n, rows, incidence):
    adj = {x:set() for x in range(1,n+1)}
    for j,c in enumerate(rows,1):
        scope = {abs(x) for x in c}
        if 0 in scope or any(x>n for x in scope):
            raise ValueError("invalid input variable")
        if incidence:
            adj[-j] = scope
            for x in scope:
                adj[x].add(-j)
        else:
            for x in scope:
                adj[x].update(scope-{x})
    return adj


def nested(n, rows, incidence=False):
    """Eliminate children before the separator and its incident variables."""
    adj = graph(n,rows,incidence)
    order = []

    def visit(block):
        cut = separator(adj,block)
        boundary = {x for x in cut if x>0}
        for c in cut:
            if c<0:
                boundary.update(adj[c] & block)
        for part in components(adj,block-cut-boundary):
            visit(part)
        order.extend(sorted(boundary))

    for part in components(adj,adj):
        visit(part)
    if sorted(order) != list(range(1,n+1)):
        raise ValueError("invalid elimination order")
    return order


def bags(n, rows, order):
    """Simulate primal fill independently of the native width guard."""
    if sorted(order) != list(range(1,n+1)):
        raise ValueError("not a permutation")
    adj = graph(n,rows,False)
    for v in order:
        later = adj.pop(v)
        yield tuple(sorted(later))
        for x in later:
            adj[x].remove(v)
            adj[x].update(later-{x})


def degree_order(n, rows):
    """Minimum current degree with the same tie rule as the native fallback."""
    adj = graph(n, rows, False)
    order = []
    while adj:
        v = min(adj, key=lambda x:(len(adj[x]), x))
        order.append(v)
        later = adj.pop(v)
        for x in later:
            adj[x].remove(v)
            adj[x].update(later-{x})
    return order


def cost(n, rows, order):
    widths = [len(b) for b in bags(n,rows,order)]
    return max(widths,default=0), sum(1<<d for d in widths)


def best_order(n, rows, incidence=False):
    """Preserve the separator width bound while considering a cheap heuristic."""
    degree = degree_order(n,rows)
    try:
        split = nested(n,rows,incidence)
    except NoSeparator:
        return degree
    return min((degree,split), key=lambda order:cost(n,rows,order))


def dimacs(path):
    head = None
    rows, buf = [], []
    with path.open("rb") as f:
        for line in f:
            w = line.split()
            if not w or w[0]==b"c":
                continue
            if head is None:
                if w[:2]!=[b"p",b"cnf"] or len(w)!=4:
                    raise ValueError("invalid DIMACS header")
                head = tuple(map(int,w[2:]))
                continue
            for lit in map(int,w):
                if lit:
                    buf.append(lit)
                else:
                    rows.append(tuple(buf))
                    buf.clear()
    if not head or min(head)<0 or buf or len(rows)!=head[1]:
        raise ValueError("incomplete DIMACS")
    return head[0], rows


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path)
    parser.add_argument("order",type=Path)
    parser.add_argument("--incidence",action="store_true")
    parser.add_argument("--best-of",action="store_true",
                        help="also try minimum degree, minimize width then cells")
    args = parser.parse_args()
    n, rows = dimacs(args.input)
    plan = best_order if args.best_of else nested
    order = plan(n,rows,args.incidence)
    width, cells = cost(n,rows,order)
    with args.order.open("x", encoding="ascii") as f:
        print(*order,file=f)
    print("Induced width",width,"total cells",cells)
