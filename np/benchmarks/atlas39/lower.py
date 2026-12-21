"""Exact lower bounds on binary branch trees with static clique leaves."""
from collections import Counter
import json
from pathlib import Path

from np.benchmarks.atlas36.audit import maximal, require
from .measure import HERE, sources

# Integer weights for the exceptional TC pivot 44 on its positive
# residual. For pivot 213 use the complementary indexing i -> 257-i.
# Check both directly against all cliques of the corresponding component.
EXTRA = {
    16:3, 31:3, 59:2, 61:1, 86:2, 103:1, 107:1, 114:1, 115:1, 121:2,
    136:3, 143:3, 154:1, 157:2, 164:2, 170:1, 178:1, 185:1, 196:1,
    199:2, 205:1, 213:2, 226:2, 227:1, 241:3,
}


def parts(adj):
    left = set(adj)
    while left:
        todo = [min(left)]
        part = set(todo)
        while todo:
            more = adj[todo.pop()]-part
            todo.extend(more)
            part.update(more)
        left -= part
        yield part


def lower(key, raw):
    lines = raw.decode().splitlines()
    n, k = map(int, lines[0].split())
    adj = {v: set() for v in range(1,n+1)}
    for line in lines[1:]:
        a,b = map(int, line.split())
        adj[a].add(b)
        adj[b].add(a)
    if key == "a917b02a":
        saved = json.loads((HERE.parent/"atlas36/audit.json").read_bytes())[key]
    else:
        saved, = [v for g,v in json.loads((HERE.parent/"atlas38/bounds.json").read_bytes()).items()
                  if g.startswith(key)]
    weights = saved["witness"]["weights"]
    require(len(weights)==n and all(type(w) is int and w>=0 for w in weights), "weights")
    cliques = maximal(adj)
    components = []
    for part in parts(adj):
        groups = [c for c in cliques if c[0] in part]
        cap = max(sum(weights[i-1] for i in c) for c in groups)
        require(cap>0, "zero capacity")
        components.append((part, groups, cap))

    def bound(drop, extra=None):
        slots = 0
        for part, groups, cap in components:
            weight = sum(weights[i-1] for i in part-drop)
            count = (weight+cap-1)//cap
            if extra and part.intersection(extra):
                require(extra.keys() <= part-drop, "extra outside the positive residual")
                require(all(type(w) is int and w>0 for w in extra.values()), "extra weights")
                high = max(sum(extra.get(i,0) for i in c) for c in groups)
                require(high==3 and sum(extra.values())==43, "bad TC certificate")
                count = max(count,(sum(extra.values())+high-1)//high)
            slots += count
        return slots

    cases = Counter()
    for v in adj:
        if bound({v}) >= k:
            cases["no"] += 1
        elif bound({v} | adj[v]) >= k-1:
            cases["yes"] += 1
        else:
            require(key=="46d75199" and v in (44,213), "unresolved pivot")
            extra = EXTRA if v==44 else {n+1-i:w for i,w in EXTRA.items()}
            require(bound({v} | adj[v], extra) >= k-1, "missing obstruction")
            cases["extra_yes"] += 1
    # On the all-negative path, deleting a vertex decreases the minimum
    # partition size by at most one (add it back in a singleton).
    depth = max(2, bound(set())-(k-1))
    return dict(n=n, k=k, root=bound(set()), blocked=dict(cases),
                min_depth=depth, min_leaves=depth+1)


if __name__ == "__main__":
    print(json.dumps({key: lower(key,raw) for key,_,_,raw in sources()}, indent=2))
