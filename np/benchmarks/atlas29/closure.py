"""Check bounded non-reachability in a relaxation of the diagnostic CNFs."""
from collections import defaultdict, deque
import json
from pathlib import Path

from np.benchmarks.atlas08.panel import cnf
from np.benchmarks.atlas26.replay import clauses
from np.benchmarks.atlas27.bound import extract, require, study
from np.native_sat.build import sha


def graph(ops, root):
    """Enumerate all allowed control transitions, ignoring other constraints."""
    edges = defaultdict(list)
    for c in range(1 << 10):
        for a,(bit,value,perm,pos) in enumerate(ops):
            if (c >> bit) & 1 == value:
                d = sum(((c >> j) & 1) << k for j,k in enumerate(perm))
                edges[c].append((d,pos,a))
    seen = {root}
    queue = [root]
    for c in queue:
        for d,_,_ in edges[c]:
            if d not in seen:
                seen.add(d)
                queue.append(d)
    return {c:edges[c] for c in queue}


def labels(edges, end, charge, size):
    """Goal distances via relaxation. Check every inequality independently."""
    costs = []
    for token in range(size):
        cost = {c:[1000]*size for c in edges}
        cost[end][token] = 0
        changed = True
        while changed:
            changed = False
            for c,arcs in edges.items():
                for d,pos,a in arcs:
                    for j,k in enumerate(pos):
                        upper = cost[d][k] + (j == charge[a])
                        if cost[c][j] > upper:
                            cost[c][j] = upper
                            changed = True
        require(cost[end][token] == 0)
        require(all(cost[c][j] <= cost[d][k] + (j == charge[a])
                    for c,arcs in edges.items() for d,pos,a in arcs for j,k in enumerate(pos)))
        costs.append(cost)
    return costs


def close(edges, start, end, costs, horizon, budget):
    # Relax the target clause to allow *every* time through horizon.
    # An earlier visit to the same full state dominates all later visits.
    root, initial = start
    goal = (end, tuple(range(len(initial))))
    q = deque([(0,root,initial)])
    reached = {}
    counts = [0]*(horizon+1)
    pruned = 0
    while q:
        depth,c,where = q.popleft()
        state = (c,where)
        if state in reached:
            continue
        if depth + sum(tab[c][j] for tab,j in zip(costs,where,strict=True)) > horizon:
            pruned += 1
            continue
        if state == goal:
            return dict(status="reachable", depth=depth)
        if len(reached) >= budget:
            return dict(status="budget")
        reached[state] = depth
        counts[depth] += 1
        if depth < horizon:
            for d,pos,_ in edges[c]:
                q.append((depth+1,d,tuple(pos[j] for j in where)))
    # Verify a finite cover certificate without relying on search order.
    def covered(c,where,t):
        if reached.get((c,where),horizon+1) <= t:
            return True
        return t + sum(tab[c][j] for tab,j in zip(costs,where,strict=True)) > horizon
    require(goal not in reached and covered(root,initial,0))
    require(all(covered(d,tuple(pos[j] for j in where),t+1)
                for (c,where),t in reached.items() if t < horizon for d,pos,_ in edges[c]))
    return dict(status="excluded", states=len(reached), by_depth=counts, pruned=pruned)


def examine(rows):
    ops,(root,items),(end,wanted),goals = extract(rows)
    require(sorted(items)==sorted(wanted) and len(set(items))==len(items))
    initial = tuple(items.index(t) for t in wanted)
    edges = graph(ops,root)
    p = study(rows)
    costs = labels(edges,end,p["charge"],len(initial))
    require([tab[root][j] for tab,j in zip(costs,initial,strict=True)] == p["initial"])
    return dict(bound=p["bound"], horizon=max(goals),
                **close(edges,(root,initial),end,costs,max(goals),100_000))


if __name__ == "__main__":
    records = {}
    for case in json.loads(Path("inputs.json").read_bytes())["instances"]:
        if case["family"] == "sliding-puzzle":
            path = cnf(case["gbd"])
            require(sha(path)==case["sha256"])
            records[case["gbd"]] = examine(clauses(path,case))
    print(json.dumps(dict(inputs=sha(Path("inputs.json")), records=records), indent=2))
