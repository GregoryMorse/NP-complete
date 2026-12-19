"""Offline census on the retired, hash-locked Atlas 2.0 sample."""
from collections import Counter, defaultdict
from hashlib import file_digest
import json
from pathlib import Path
import subprocess
import tempfile
from time import perf_counter

PANEL=Path(__file__).resolve().parents[1]/"atlas20"/"panel"
BINS=Path("np/tmp/native-sat-v1")


def sha(p):
    with p.open("rb") as f:
        return file_digest(f,"sha256").hexdigest()


def inputs():
    for item in json.loads((PANEL/"inputs.json").read_bytes())["instances"]:
        p=Path("cases")/(item["gbd"]+".cnf")
        if sha(p)!=item["sha256"]:
            raise ValueError(p)
        yield item,p


def matching(rows):
    # Independent audit of every unordered pair on both sides.
    graph=defaultdict(list)
    vertices=[]
    for c in rows:
        if len(c)==2:
            x,y=c
            graph[-x].append(y)
            graph[-y].append(x)
        else:
            vertices.append(c)
    ends=defaultdict(list)
    for i,c in enumerate(vertices):
        for x in c:
            ends[x].append(i)
    if {len(v) for v in ends.values()}!={2}:
        return dict(incidence=dict(Counter(map(len,ends.values()))))
    color={0:0}
    queue=[0]
    for i in queue:
        for x in vertices[i]:
            j=sum(ends[x])-i
            if j not in color:
                queue.append(j)
                color[j]=1-color[i]
            if color[i]==color[j]:
                raise ValueError("not bipartite")
    if len(color)!=len(vertices):
        raise ValueError("disconnected")
    distances=[Counter(),Counter()]
    for x in ends:
        depth={x:0}
        queue=[x]
        for u in queue:
            for v in graph[u]:
                if v not in depth:
                    queue.append(v)
                    depth[v]=depth[u]+1
        for i in ends[x]:
            for y in vertices[i]:
                if y>x:
                    distances[color[i]][depth[-y]]+=1
    return dict(edges=len(ends),sides=[list(color.values()).count(i) for i in range(2)],
                shortest=[dict(sorted(d.items())) for d in distances])


def census(item,p):
    widths=Counter()
    units=set()
    used=set()
    binary=Counter()
    shapes=Counter()
    rows=[]
    with p.open("rb") as src:
        for line in src:
            if line.startswith((b"p",b"c")) or not line.strip():
                continue
            c=list(map(int,line.split()))
            if c.pop()!=0 or not c or 0 in c:
                raise ValueError("expected one nonempty clause per line")
            widths[len(c)]+=1
            used.update(map(abs,c))
            if len(c)==1:
                units.add(c[0])
            if len(c)==2:
                binary[sum(x>0 for x in c)]+=1
            if len(c)<=4:
                shapes[len(c),sum(x>0 for x in c)]+=1
            if item["family"]=="perfect-matching":
                rows.append(c)
    if sum(widths.values())!=item["m"]:
        raise ValueError(p)
    rec=dict(gbd=item["gbd"],family=item["family"],variables=len(used),units=len(units),
             widths=dict(sorted(widths.items())),binary_positive=dict(sorted(binary.items())),
             signs={f"{k}/{j}":v for (k,j),v in sorted(shapes.items())})
    if rows:
        rec["matching"]=matching(rows)
    with tempfile.TemporaryDirectory(dir=".") as d:
        dst=Path(d)/"out"
        start=perf_counter()
        subprocess.run([BINS/"atlas-rewrite","adaptive","lrat",p,dst],check=True,timeout=30)
        rec["rewrite_seconds"]=perf_counter()-start
        rec["applied"]=(dst/"stats").exists()
        for name in ("ready","stats","ir"):
            if (dst/name).is_file():
                rec[name]=list(map(int,(dst/name).read_text().splitlines()[0].split()))
        if (dst/"matrix").exists():
            rec["matrix"]=True
        rec["indexed"]=(dst/"index").exists()
    return rec


if __name__=="__main__":
    data=[]
    for item,path in inputs():
        r=census(item,path)
        print(item["gbd"][:8],r["applied"],r["widths"] if len(r["widths"])<9 else len(r["widths"]),
              r["units"],flush=True)
        data.append(r)
    result=dict(lock=sha(PANEL/"inputs.json"),rewrite=sha(BINS/"atlas-rewrite"),cases=data)
    Path("census.json").write_text(json.dumps(result,indent=2)+"\n")
