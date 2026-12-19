"""Descriptive diagnostics only. A reduced pattern is not a certificate."""
from collections import defaultdict, Counter
from itertools import combinations
import json
from pathlib import Path
from .inspect_panel import inputs, sha, PANEL


def unit_reduce(rows):
    queue=[]
    occ=defaultdict(list)
    left=list(map(len,rows))
    for i,c in enumerate(rows):
        if len(c)==1:
            queue.append(c[0])
        for x in c:
            occ[x].append(i)
    live=set()
    for x in queue:
        if x in live:
            continue
        if -x in live:
            raise ValueError("unit conflict")
        live.add(x)
        for i in occ[-x]:
            left[i]-=1
            if left[i]==1:
                queue.extend(v for v in rows[i] if -v not in live)
    return len(live),[tuple(x for x in c if -x not in live)
                      for c in rows if not any(x in live for x in c)]


def quotient(rows):
    g=defaultdict(list)
    for c in rows:
        if len(c)==2:
            x,y=c
            g[-x].append(y)
            g[-y].append(x)
    order=[]
    seen=set()
    for root in list(g):
        if root in seen:
            continue
        stack=[(root,False)]
        while stack:
            x,done=stack.pop()
            if done:
                order.append(x)
            elif x not in seen:
                seen.add(x)
                stack.append((x,True))
                stack.extend((v,False) for v in g.get(x,()) if v not in seen)
    alias={}
    for root in reversed(order):
        if root in alias:
            continue
        queue=[root]
        alias[root]=root
        for x in queue:
            for v in g.get(-x,()):
                if -v not in alias:
                    alias[-v]=root
                    queue.append(-v)
        rep=min(queue,key=abs)
        for x in queue:
            alias[x]=rep
    if any(alias.get(-x,-x)!=-rep for x,rep in alias.items()):
        raise ValueError("inconsistent signed SCCs")
    out=set()
    for c in rows:
        t={alias.get(x,x) for x in c}
        if not any(-x in t for x in t):
            out.add(tuple(sorted(t)))
    return sum(x!=v and x>0 for x,v in alias.items()),list(out)


def profile(rows):
    binary=set()
    parity=Counter()
    for c in rows:
        if len(c)==2:
            x,y=c
            binary.update(((x,y),(y,x)))
        if len(c)==3:
            parity[tuple(sorted(map(abs,c))),sum(x>0 for x in c)%2]+=1
    eo=0
    gates=0
    for c in rows:
        if 3<=len(c)<=64:
            eo+=all((-x,-y) in binary for x,y in combinations(c,2))
            gates+=any(all((-x,-y) in binary for y in c if y!=x) for x in c)
    return dict(widths=dict(sorted(Counter(map(len,rows)).items())),
                variables=len({abs(x) for c in rows for x in c}),
                pairwise_eo=eo,or_clauses=gates,xor_tables=sum(n==4 for n in parity.values()))


def audit(item,p):
    with p.open("rb") as f:
        rows=[tuple(map(int,line.split()[:-1])) for line in f if line[:1] not in (b"p",b"c") and line.strip()]
    if len(rows)!=item["m"] or any(len(set(map(abs,c)))!=len(c) for c in rows):
        raise ValueError("expected simple clauses")
    fixed,live=unit_reduce(rows)
    aliases,final=quotient(live)
    return dict(gbd=item["gbd"],fixed=fixed,aliases=aliases,
                raw=profile(set(tuple(sorted(c)) for c in rows)),
                propagated=profile(set(tuple(sorted(c)) for c in live)),normalized=profile(final))


if __name__=="__main__":
    data=[]
    for item,p in inputs():
        if item["family"] in ("auto-correlation","rubikcube","perfect-matching"):
            trial=audit(item,p)
            print(item["gbd"][:8],trial["fixed"],trial["aliases"],trial["normalized"],flush=True)
            data.append(trial)
    Path("normalize.json").write_text(json.dumps(dict(lock=sha(PANEL/"inputs.json"),cases=data),indent=2)+"\n")
