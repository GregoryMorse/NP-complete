"""Validate independent-set witnesses and every binary branch and clique leaf."""
import json
from pathlib import Path
import subprocess
from time import perf_counter

KEYS = ("46d75199", "a6ed647f", "a917b02a")


def require(ok):
    if not ok:
        raise ValueError("invalid graph certificate")


def verify(adj, trees):
    used = set()
    leaves = 0
    depth = 0
    upper = lower = 0
    for tree in trees:
        vertices = set(tree["vertices"])
        require(vertices and len(vertices) == len(tree["vertices"]) and vertices <= adj.keys())
        require(not used & vertices)
        require(all(adj[i] <= vertices for i in vertices))
        used.update(vertices)
        chosen = set(tree["lower"])
        require(chosen <= vertices and len(chosen) == len(tree["lower"]))
        require(all(not adj[i] & chosen for i in chosen))
        lower += len(chosen)
        upper += tree["slots"]
        stream = iter(tree["preorder"])

        def visit(live, slots, level):
            nonlocal leaves, depth
            node = next(stream, None)
            require(slots >= 0)
            if type(node) is int:
                require(node in live)
                visit(live - adj[node] - {node}, slots-1, level+1)
                visit(live - {node}, slots, level+1)
            else:
                require(type(node) is list and len(node) <= slots)
                flat = [i for group in node for i in group]
                require(len(flat) == len(live) and set(flat) == live)
                for group in node:
                    require(group and all(set(group)-{i} <= adj[i] for i in group))
                leaves += 1
                depth = max(depth, level)

        visit(vertices, tree["slots"], 0)
        require(next(stream, False) is False)
    require(used == set(adj))
    return dict(lower=lower, upper=upper, leaves=leaves, depth=depth)


def probe(exe, raw, budget, clique, split):
    lines = raw.decode().splitlines()
    n, k = map(int, lines[0].split())
    adj = {v: set() for v in range(1, n+1)}
    for line in lines[1:]:
        a, b = map(int, line.split())
        adj[a].add(b)
        adj[b].add(a)
    start = perf_counter()
    res = subprocess.run([exe, str(budget), str(int(clique)), str(int(split))],
                         input=raw, stdout=subprocess.PIPE, check=True, timeout=120)
    elapsed = perf_counter()-start
    data = json.loads(res.stdout)
    trees = data.pop("trees")
    cert = verify(adj, trees)
    return dict(**data, **{f"cert_{a}": b for a,b in cert.items()}, seconds=elapsed,
                n=n, k=k, closed=cert["upper"]<k, budget=budget, clique=clique, split=split), trees
