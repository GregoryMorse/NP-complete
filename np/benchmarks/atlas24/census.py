"""Descriptive transition census on retired, hash-locked CNFs."""
from collections import defaultdict, Counter
import hashlib
from itertools import combinations
import json
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]
PANELS = ("atlas08/inputs1.json", "atlas20/panel/inputs.json")
SELECT = {"744199df","e4058a36","e823071e","53d23b2b","b358bf71"}


def selected():
    for path in PANELS:
        for item in json.loads((BASE/path).read_bytes())["instances"]:
            if item["gbd"][:8] in SELECT:
                yield item


def source(item):
    path = Path("cases")/(item["gbd"]+".cnf")
    if hashlib.sha256(path.read_bytes()).hexdigest()!=item["sha256"]:
        raise ValueError(path)
    return path


def read(item):
    with source(item).open("rb") as f:
        rows = [tuple(map(int,line.split()[:-1])) for line in f
                if line.strip() and line[:1] not in (b"p",b"c")]
    if len(rows)!=item["m"]:
        raise ValueError("unexpected DIMACS layout")
    return rows


def profile(rows):
    # Signed edges. For a fixed source, cache only the destinations
    # queried by another literal in a candidate row, never all paths.
    adj = defaultdict(set)
    ternary = set()
    for c in rows:
        if len(c)==2:
            x,y = c
            adj[-x].add(y)
            adj[-y].add(x)
        if len(c)==3:
            ternary.add(tuple(sorted(c)))
    requested = defaultdict(set)
    hits = defaultdict(set)
    explicit, semantic, guards, guarded = Counter(), Counter(), Counter(), Counter()
    cubes = defaultdict(dict)
    for c in rows:
        if len(c)<3:
            continue
        for x,y in combinations(c,2):
            requested[x].add(-y)
        if len(c)==3:
            for g in c:
                x,y = sorted((u for u in c if u!=g), key=abs)
                # If -g is true then the two signs encode an equality.
                if tuple(sorted((g,-x,-y))) in ternary and x>0:
                    guarded[-g]+=1
                if -x in adj.get(g,()) and -y in adj.get(g,()):
                    cubes[abs(x),abs(y)][-x,-y] = g
                if x*y<0 and g<0:
                    guards[-g]+=1
    for x,targets in requested.items():
        seen = {x}
        todo = [x]
        for u in todo:
            for v in adj.get(u,()):
                if v not in seen:
                    todo.append(v)
                    seen.add(v)
        hits[x] = targets & seen
    for c in rows:
        if len(c)>=3:
            if all(-y in adj.get(x,()) for x,y in combinations(c,2)):
                explicit[len(c)]+=1
            if all(-y in hits[x] for x,y in combinations(c,2)):
                semantic[len(c)]+=1
    split = Counter(",".join(map(str,sorted(len(adj[g])-2 for g in signs.values())))
                    for signs in cubes.values() if len(signs)==4)
    return dict(widths=Counter(map(len,rows)), explicit_eo=explicit, split_fanout=split,
                implication_eo=semantic, signed_copy_guards=Counter(guarded.values()),
                binary_action_pairs=sum(1 for c in rows if len(c)==2 and min(c)>0 and
                                        min(guards[x] for x in c)>=2),
                split_selectors=sum(len(signs)==4 for signs in cubes.values()))


def placements(rows):
    # Recover the 24 length-four patterns and check every translation.
    adj = defaultdict(set)
    for c in rows:
        if len(c)==2:
            x,y = c
            adj[-x].add(y)
            adj[-y].add(x)
    for offset in range(0,132,4):
        for x,y in combinations(range(offset+1,offset+5),2):
            if -y not in adj[x]:
                raise ValueError("missing position exclusion")
    patterns = set()
    for c in rows:
        if len(c)!=30:
            continue
        shape = set()
        for start,x in enumerate(c):
            seen, todo = {x}, [x]
            for u in todo:
                for v in adj.get(u,()):
                    if v not in seen:
                        seen.add(v)
                        todo.append(v)
            word = sorted(z-1-4*start for z in seen if 0<z<=132)
            if [z//4 for z in word]!=list(range(4)) or len({z%4 for z in word})!=4:
                raise ValueError("not a permutation placement")
            shape.add(tuple(z%4 for z in word))
        if len(shape)!=1:
            raise ValueError("placement changes across windows")
        patterns.update(shape)
    if len(patterns)!=24:
        raise ValueError("missing permutation")
    return dict(patterns=len(patterns),starts=30,positions=33,width=4)


def petri(rows):
    # Check every aligned exclusion, including the truncated domains.
    choices = [c for c in rows if min(c)>0]
    width = max(map(len,choices))
    if not all(c==tuple(range(i*width+1,i*width+1+min(i+1,width)))
               for i,c in enumerate(choices)):
        raise ValueError("unrecognized domains")
    edges = defaultdict(int)
    for c in rows:
        if min(c)>0:
            continue
        (i,a),(j,b) = (divmod(-x-1,width) for x in c)
        if min(i,j)<0 or i==j or a!=b:
            raise ValueError("unaligned exclusion")
        edges[min(i,j),max(i,j)] |= 1<<a
    n = len(choices)
    if not all(bits==(1<<width)-1 for bits in edges.values()):
        raise ValueError("incomplete exclusion")
    gaps = [(i,j) for i,j in combinations(range(n),2) if (i,j) not in edges]
    if sorted(x for gap in gaps for x in gap)!=list(range(n)):
        raise ValueError("complement is not a perfect matching")
    return dict(slots=width,vertices=n,edges=len(edges),nonedges=len(gaps),
                maximum_clique=len(gaps))


if __name__=="__main__":
    data = {}
    for item in selected():
        rows = read(item)
        stats = profile(rows)
        if item["family"]=="petrinet-concurrency":
            stats["coloring"] = petri(rows)
        if item["family"]=="minimal-superpermutation":
            stats["placements"] = placements(rows)
        data[item["gbd"]] = stats
        print(item["family"],stats,flush=True)
        del rows
    Path("census.json").write_text(json.dumps(data,indent=2)+"\n",encoding="ascii",newline="\n")
