"""Count how much of the entire depth-one baseline Kissat reached."""
from pathlib import Path
import json
from .compare import base,cases,sha
from .verify import overlap,clauses


def audit(i=0):
    c=cases[i]
    path=base.cnf(c["gbd"])
    if sha(path)!=c["sha256"]:
        raise ValueError("input drift")
    rows=list(clauses(path,c))
    binary={frozenset(r) for r in rows if len(r)==2}
    drivers={}
    for row in rows:
        if not 3<=len(row)<=17:
            continue
        for x in row:
            key=tuple(sorted(-y for y in row if y!=x))
            if all(frozenset((-x,y)) in binary for y in key):
                if abs(x) in drivers:
                    raise ValueError("ambiguous")
                drivers[abs(x)]=(x,key)
    leaders={}
    links=[]
    mapping={}
    for v,(x,key) in drivers.items():
        if any(abs(y) in drivers for y in key):
            raise ValueError("higher depth")
        if key in leaders:
            y=leaders[key] if x>0 else -leaders[key]
            mapping[v]=y
            links.append((v,y))
        else:
            leaders[key]=x
    projected=set()
    for r in rows:
        image=frozenset(mapping.get(x,x) if x>0 else -mapping.get(-x,-x) for x in r)
        if all(-x not in image for x in image):
            projected.add(image)
    events=json.loads(Path("events-0.json").read_bytes())
    return dict(gbd=c["gbd"],drivers=len(drivers),pairs=len(links),unique_after=len(projected),
                direct=overlap(events["congruence"],links),source=sha(Path(__file__)))


if __name__=="__main__":
    result=audit()
    base.base.save(Path("depth.json"),result)
    print(result)
