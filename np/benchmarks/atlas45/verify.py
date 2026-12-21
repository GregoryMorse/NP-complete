"""Independent validation of RUP prefixes and signed projection, including timeouts."""
from pathlib import Path
import tempfile
import json
from np.benchmarks.atlas33.strict import clauses,steps,unit


def literal(l,x):
    return x.get(l,l) if l>0 else -x.get(-l,-l)


def check(src,c,folder):
    events = [tuple(map(int,line.split())) for line in (folder/"merges").read_text().splitlines()]
    targets = {}
    parent = {}
    for x,y,f,g in events:
        if not 0<x<=c["n"] or not 0<abs(y)<=c["n"] or x in parent or abs(y) in parent or x==abs(y):
            raise ValueError("invalid merge")
        parent[x]=y
        targets[f]=(-x,y)
        targets[g]=(x,-y)
    flat={}
    for x,y in reversed(list(parent.items())):
        flat[x]=literal(y,flat)
    if events and flat!=dict(tuple(map(int,line.split())) for line in (folder/"map").read_text().splitlines()):
        raise ValueError("map mismatch")
    with (folder/"prefix").open("rb") as f:
        m=c["m"]
        needed=set()
        for i,row,hints in steps(f,m):
            if row is not None:
                needed.update(j for j in hints if j<=m)
        db={j:r for j,r in enumerate(clauses(src,c),1) if j in needed}
        removed=set()
        last=m
        for i,row,hints in steps(f,m):
            if row is None:
                for j in hints:
                    if j in removed:
                        raise ValueError("double deletion")
                    removed.add(j)
                    db.pop(j,None)
                continue
            unit(row,hints,db)
            if targets.pop(i,row)!=row:
                raise ValueError("wrong implication")
            db[i]=row
            last=i
    if targets:
        raise ValueError("missing implication")
    if not events:
        return last-m
    # Compare both the actual retained clause numbers and the semantics of
    # mapping every original row. Only tautologies may disappear.
    with (folder/"ids").open() as f:
        size,high=map(int,f.readline().split())
        if high!=last or size!=last-len(removed):
            raise ValueError("invalid projection size")
        ids=iter(map(int,f))
        raw=iter(clauses(src,c))
        rewritten=iter(clauses(folder/"rewrite.cnf",dict(n=c["n"],m=size)))
        expected=mapped_count=0
        with tempfile.TemporaryFile(mode="w+t") as changed:
            def match(i,r):
                if next(ids)!=i or tuple(sorted(set(next(rewritten))))!=r:
                    raise ValueError("proof/solver mismatch")
            for i,r in enumerate(raw,1):
                norm=tuple(sorted(set(r)))
                new=tuple(sorted({literal(x,flat) for x in r}))
                if i not in removed:
                    if norm!=new:
                        raise ValueError("unmapped original")
                    match(i,norm)
                    expected+=1
                elif all(-x not in new for x in new):
                    changed.write(" ".join(map(str,new))+"\n")
            changed.seek(0)
            changed=iter(changed)
            for i in range(m+1,last+1):
                if i not in removed:
                    new=tuple(map(int,next(changed).split()))
                    if tuple(db[i])!=new:
                        raise ValueError("wrong image")
                    match(i,new)
                    mapped_count+=1
            if (next(ids,None)!=None or next(rewritten,None)!=None or next(changed,None)!=None
                    or expected+mapped_count!=size):
                raise ValueError("incomplete projection")
    return last-m


def overlap(events,links):
    # Signed equivalence closure, including Kissat extension variables.
    parent={}
    def find(lit):
        path=[]
        while abs(lit) in parent:
            path.append(lit)
            lit=literal(lit,parent)
        for x in path:
            parent[abs(x)]=lit if x>0 else -lit
        return lit
    for a,b in events:
        a,b=find(a),find(b)
        if a==-b:
            raise ValueError("contradictory link history")
        if a!=b:
            parent[abs(a)]=b if a>0 else -b
    return sum(find(x)==find(y) for x,y in links)


if __name__=="__main__":
    from .compare import projection,EXE,sha,cases,base
    records=[]
    for info in json.loads(Path("observed.json").read_bytes())["records"]:
        i=info["index"]
        c=cases[i]
        src=base.cnf(c["gbd"])
        path=Path(f"events-{i}.json")
        if sha(path)!=info["sha"] or sha(src)!=c["sha256"]:
            raise ValueError("artifact drift")
        observed=json.loads(path.read_bytes())
        both=observed["sweep"]+observed["congruence"]
        for mode in ("full","rup"):
            with tempfile.TemporaryDirectory(dir=".") as name:
                folder=Path(name)
                stats=projection(src,folder,mode)
                print(i,mode,stats,flush=True)
                links=[tuple(map(int,l.split()[:2])) for l in (folder/"merges").read_text().splitlines()]
                checked=check(src,c,folder)
                if checked!=stats["steps"] or len(links)!=stats["merged"]:
                    raise ValueError("wrong totals")
                records.append(dict(index=i,mode=mode,gbd=c["gbd"],stats=stats,
                    prefix=sha(folder/"prefix"),merges=sha(folder/"merges"),
                    output=sha(folder/"rewrite.cnf") if links else None,
                    sweep=overlap(observed["sweep"],links),congruence=overlap(observed["congruence"],links),
                    either=overlap(both,links),extensions=sum(max(abs(x),abs(y))>c["n"] for x,y in both)))
    base.base.save(Path("checked.json"),dict(binary=sha(EXE),observed=sha(Path("observed.json")),
                   runner=sha(Path(__file__)),records=records))
