"""Necessary sign-pattern counts for explicit width <= 3 parity gates."""
from collections import Counter
import json
from pathlib import Path

from np.benchmarks.blind25.data import cnf, locked, selection, sha


def signs(lines,n):
    counts = Counter()
    # A long positive clause on assignment literals and a binary
    # exclusion on their complements both nominate the same orientation.
    orientation = bytearray(n+1)
    long_degree = [0]*(n+1)
    groups = []
    stride = (n+8)//8
    conflicts = bytearray((n+1)*stride)
    clause = []
    for line in lines:
        words = line.split()
        if not words or words[0] in (b"p", b"c"):
            continue
        if words[0] == b"%":
            break
        for word in words:
            if word == b"0":
                width = len(clause)
                counts[width,sum(l<0 for l in clause)] += 1
                for l in clause:
                    v = abs(l)
                    orientation[v] |= 1 if (l > 0) == (width > 2) else 2
                    if width > 2:
                        long_degree[v] += 1
                if width == 2:
                    a,b = sorted(map(abs,clause))
                    conflicts[a*stride+(b>>3)] |= 1 << (b&7)
                elif width > 2:
                    groups.append(list(map(abs,clause)))
                clause.clear()
            else:
                clause.append(int(word))
    if clause:
        raise ValueError("unfinished clause")
    # Prove at-most-one from an explicit exclusion for EVERY pair.
    missing = duplicates = 0
    incidence = [[] for _ in range(n+1)]
    for i,group in enumerate(groups):
        group.sort()
        duplicates += len(group)-len(set(group))
        for j,b in enumerate(group):
            incidence[b].append(i)
            for a in group[:j]:
                if not conflicts[a*stride+(b>>3)] & (1 << (b&7)):
                    missing += 1
    details = dict(repeated_long_variables=duplicates,missing_exclusions=missing,
                   long_clauses=len(groups))
    if not duplicates and all(len(x)==2 for x in incidence[1:]):
        graph = [set() for _ in groups]
        edges = Counter(tuple(x) for x in incidence[1:])
        for a,b in edges:
            graph[a].add(b)
            graph[b].add(a)
        missing_parallel = 0
        for g in groups:
            for j,b in enumerate(g):
                for a in g[:j]:
                    if incidence[a]==incidence[b] and not conflicts[a*stride+(b>>3)] & (1 << (b&7)):
                        missing_parallel += 1
        color = {}
        sizes = []
        bipartite = True
        for root in range(len(groups)):
            if root in color:
                continue
            q = [root]
            color[root] = 0
            for u in q:
                for v in graph[u]:
                    if v not in color:
                        color[v] = 1-color[u]
                        q.append(v)
                    if color[v]==color[u]:
                        bipartite = False
            sizes.append(len(q))
        details.update(component_sizes=sizes,bipartite=bipartite,
                       missing_parallel=missing_parallel,missing_cross=missing-missing_parallel,
                       color_sizes=sorted(Counter(color.values()).values()),
                       pair_multiplicity=sorted(Counter(edges.values()).items()))
    return counts,orientation.count(3),sorted(Counter(long_degree[1:]).items()),details


def bounds(counts):
    # Every explicit gate needs every forbidden sign pattern, on the
    # same support. Ignoring support and order can only overestimate.
    return dict(unit=counts[1,0]+counts[1,1],
                binary=min(counts[2,0],counts[2,2])+counts[2,1]//2,
                ternary=min(counts[3,0],counts[3,2]//3)+min(counts[3,3],counts[3,1]//3))


def census():
    cases = {i["gbd"]:i for i in selection()["instances"] if i["family"]=="graph-isomorphism"}
    records = []
    for r in locked():
        gbd = r["gbd"]
        if gbd not in cases:
            continue
        path = cnf(gbd)
        if sha(path)!=r["sha256"]:
            raise ValueError("input changed")
        with path.open("rb") as f:
            counts,mixed,degree,details = signs(f,r["n"])
        if sum(counts.values())!=r["m"]:
            raise ValueError("clause count mismatch")
        upper = bounds(counts)
        if not mixed:
            upper["binary"] = 0
        records.append(dict(gbd=gbd,filename=cases[gbd]["filename"],sha256=r["sha256"],
                            n=r["n"],m=r["m"],upper_bounds=upper,
                            inconsistent_orientations=mixed,long_degree_count=degree,incidence=details,
                            width_negative_count=[[w,s,v] for (w,s),v in sorted(counts.items())]))
    return dict(script_sha256=sha(Path(__file__)),records=records)


if __name__=="__main__":
    print(json.dumps(census(),indent=2))
