"""Exact, instance-scoped encoding checks on seven *retired* DIMACS inputs.

The variable order comes from the specific generators, not a recognizer.
Replay uses only the standard library and the pinned CNFs. Only discovery of
the small graph certificates needs scipy. No floating point result is trusted.
"""
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations
import json
from pathlib import Path
import sys
import warnings

from .run import clauses, sources

GRAPHS = {"4a8285a5": (256, 68), "a917b02a": (512, 67), "dd5fc8da": (256, 70),
          "6c52aca5": (256, 71), "cccee4b0": (512, 96)}
COVERS = {"5a0120a4": (63, 27, 4), "f293dc11": (66, 35, 3)}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def machine(n, k):
    """The full multiset of non-graph clauses, including redundant copies."""
    last = n
    prev = []
    for i in range(1, n+1):
        row = list(range(last+1, last+min(i, k)+2))
        last = row[-1]
        live = row[max(0, k-(n-i)):]
        yield tuple(live)
        for a, b in combinations(live, 2):
            yield -a, -b
        for x in row[:max(0, k-(n-i))]:
            yield -x,
        if i == 1:
            yield 1, row[0]
            yield -1, row[1]
        for j, a in enumerate(prev):
            if j == k:
                yield -a, -i
                yield -a, row[k]
                yield -row[k], -i, prev[k-1]
                yield -row[k], i, a
                yield -row[k], -prev[k-1], i
                yield -row[k], -a, -i
                continue
            b, c = row[j:j+2]
            yield -a, -i, c
            yield -a, i, b
            yield -c, -i, a
            yield -b, i, a
            yield -c, -a, i
            yield -b, -a, -i
        prev = row


def graph(rows, n, k):
    expected = Counter(tuple(sorted(row)) for row in machine(n,k))
    adj = {v: set() for v in range(1,n+1)}
    for row in rows:
        if len(row) == 2 and -n <= min(row) and max(row) < 0:
            a,b = map(abs,row)
            require(a != b and b not in adj[a], "unexpected edge")
            adj[a].add(b)
            adj[b].add(a)
        else:
            key = tuple(sorted(row))
            if expected[key] <= 0:
                raise ValueError(f"unmatched counter clause {row}")
            expected[key] -= 1
    require(not any(expected.values()), "incomplete counter")
    return adj


def maximal(adj):
    # Bron-Kerbosch with a pivot, all vertices including isolates.
    def visit(path, p, x):
        if not (p or x):
            yield path
            return
        pivot = max(p | x, key=lambda a: len(adj[a] & p))
        for a in sorted(p - adj[pivot]):
            yield from visit(path+[a], p & adj[a], x & adj[a])
            p.remove(a)
            x.add(a)
    return list(visit([], set(adj), set()))


def certify(adj, cliques, k, proof):
    n = len(adj)
    if "partition" in proof:
        groups = proof["partition"]
        require(len(groups) < k and sorted(sum(groups, [])) == list(range(1,n+1)),
                "wrong size or incomplete partition")
        require(all(group and all(b in adj[a] for a,b in combinations(group,2))
                    for group in groups), "non-clique")
        return {"partition_size": len(groups)}
    w = proof["weights"]
    require(len(w)==n and all(type(a) is int and a>=0 for a in w), "bad dual")
    top = max(sum(w[a-1] for a in group) for group in cliques)
    require(top > 0 and sum(w) > (k-1)*top, "insufficient lower bound")
    return {"weight":sum(w), "max_clique_weight":top, "necessary":(sum(w)+top-1)//top}


def discover(n, k, cliques):
    import numpy as np
    import scipy.optimize as opt
    a = np.zeros((len(cliques),n))
    for i,group in enumerate(cliques):
        a[i,np.array(group)-1] = 1
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore",message="Unrecognized options detected.*threads")
        dual = opt.linprog(-np.ones(n), A_ub=a, b_ub=np.ones(len(a)),options={"threads":1})
        require(dual.success, "no dual")
        if -dual.fun > k-1:
            return dict(weights=np.rint(dual.x*100000).astype(int).tolist())
        result = opt.milp(np.ones(len(a)),integrality=1,
                          constraints=opt.LinearConstraint(a.T,lb=1),
                          options={"threads":1,"time_limit":30,"mip_rel_gap":0})
    require(result.x is not None, "no cover")
    used, parts = set(), []
    for group, flag in zip(cliques, result.x):
        if flag>.5 and set(group)-used:
            parts.append(sorted(set(group)-used))
            used.update(group)
    return dict(partition=parts)


class Diagram:
    """Reduced ordered Boolean diagrams. IDs 0/1 are the two terminals."""
    def __init__(self, n):
        self.nodes = [(n+1,0,0),(n+1,1,1)]
        self.index = {}
        self.memo = {}
        self.inverse = {0:1,1:0}

    def node(self, v, lo, hi):
        if lo == hi:
            return lo
        key = v,lo,hi
        if key not in self.index:
            require(len(self.nodes)<1500000, "diagram budget")
            self.index[key] = len(self.nodes)
            self.nodes.append(key)
        return self.index[key]

    def neg(self, a):
        if a not in self.inverse:
            v,l,h = self.nodes[a]
            b = self.node(v,self.neg(l),self.neg(h))
            self.inverse[a], self.inverse[b] = b,a
        return self.inverse[a]

    def meet(self, a, b):
        if a>b:
            a,b = b,a
        if a<2 or a==b:
            return b if a else 0
        key = a,b
        if key not in self.memo:
            require(len(self.memo)<2500000, "apply budget")
            x,l,h = self.nodes[a]
            y,p,q = self.nodes[b]
            if x<y:
                p=q=b
            elif y<x:
                l=h=a
            self.memo[key] = self.node(min(x,y),self.meet(l,p),self.meet(h,q))
        return self.memo[key]

    def join(self,a,b):
        return self.neg(self.meet(self.neg(a),self.neg(b)))

    def threshold(self,n,k):
        row = [1]+[0]*k
        for i in range(n,0,-1):
            row = [1]+[self.node(i,row[j],row[j-1]) for j in range(1,k+1)]
        return row[k]


def cardinality(rows, variables, n, cap, width):
    demands, gates, rejects, other = [],defaultdict(list),[],[]
    for row in rows:
        if min(row)>0:
            require(len(set(row)) == len(row) == width and max(row)<=n, "bad cover")
            demands.append(row)
        elif max(row)<0:
            require(len(row)==2 and max(row)<-n, "unexpected final test")
            rejects.append(row)
        elif row[0]>n and max(row[1:])<0:
            deps = [-x for x in row[1:]]
            require(all(x<=n or x>row[0] for x in deps), "non-topological gate")
            gates[row[0]].append(deps)
        else:
            other.append(row)
    require(set(gates)==set(range(n+1,variables+1)), "incomplete circuit")
    # Forward clauses force at least these values for every primary assignment.
    # This particular assignment to the auxiliary variables also satisfies
    # every reverse clause, so it witnesses the existential projection.
    d = Diagram(n)
    bits = {i:d.node(i,0,1) for i in range(1,n+1)}
    shapes = Counter()
    for out in range(variables,n,-1):
        terms = gates[out]
        shapes[tuple(sorted(map(len,terms)))] += 1
        values = (reduce(d.meet, (bits[v] for v in term)) for term in terms)
        bits[out] = reduce(d.join, values)
    for row in other:
        require(reduce(d.join, (bits[x] if x>0 else d.neg(bits[-x]) for x in row))==1,
                "reverse clause fails under canonical gate values")
    fail = reduce(d.join,(d.meet(bits[-x],bits[-y]) for x,y in rejects))
    require(fail == d.threshold(n,cap+1), "counter projection differs from claimed cap")
    return dict(demands=len(demands), width=width, inputs=n, cap=cap,
                gates=len(gates), tests=len(rejects), reverse=len(other),
                terms={"+".join(map(str,k)):v for k,v in sorted(shapes.items())},
                nodes=len(d.nodes))


def evaluate(c, src, witness=None):
    key = c["gbd"][:8]
    rows = clauses(src,c)
    if key in GRAPHS:
        n,k = GRAPHS[key]
        adj = graph(rows,n,k)
        cliques = maximal(adj)
        if witness is None:
            witness = discover(n,k,cliques)
        summary = certify(adj,cliques,k,witness)
        info = dict(vertices=n, target=k, edges=sum(map(len,adj.values()))//2,
                    maximal=len(cliques), max_size=max(map(len,cliques)), **summary,
                    witness=witness)
    else:
        info = cardinality(rows,c["n"],*COVERS[key])
    return dict(gbd=c["gbd"],sha256=c["sha256"],**info)


def main():
    generate = sys.argv[1:]==["--generate"]
    path = Path(__file__).with_name("audit.json")
    saved = {} if generate else json.loads(path.read_bytes())
    records = {}
    for c,src in sources():
        key = c["gbd"][:8]
        if key not in GRAPHS and key not in COVERS:
            continue
        result = evaluate(c,src,None if generate else saved[key].get("witness"))
        print(key, {k:v for k,v in result.items() if k not in ("witness","terms","sha256","gbd")}, flush=True)
        records[key] = result
    require(set(records)==GRAPHS.keys()|COVERS.keys(), "missing input")
    if generate:
        with Path("audit.json").open("x") as f:
            json.dump(records,f,indent=2)
            f.write("\n")
    else:
        require(saved==records,"audit mismatch")


if __name__ == "__main__":
    main()
