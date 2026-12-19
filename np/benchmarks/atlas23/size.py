"""Inputs for the adjacent-exclusion and pruning census."""
from pathlib import Path
import hashlib
import json
import subprocess
from np.benchmarks.atlas22.decoder import transitions, pieces, compose
from np.benchmarks.atlas22.study import orient,LOCK


def case(a):
    ps, names, allowed, pins, _, _, _, _, binary = transitions(a)
    tail = allowed[-1]
    cut = allowed.index(tail)
    _, raw = pieces(ps,names,pins)
    coords = [orient(part,tail) for part in raw]
    face = [x for x,y in names[0]]
    face = [sorted(set(face)).index(x) for x in face]
    identity = tuple((i,0) for i in range(144))
    inverse = [next(j for j,r in enumerate(ps) if compose(p,r)==identity) for p in ps]
    data = [x for part in coords for p in part["actions"] for x in p]
    data += sum((p["initial"] for p in coords),[])
    data += [cut,*face,*inverse,*tail]
    for t,here in enumerate(names):
        for prev in range(19):
            data.append(sum(1<<j for j in allowed[t] if t==0 or prev==18 or
                            frozenset((-names[t-1][prev][0],-here[j][0])) not in binary))
    return data


def cases():
    for item in json.loads(LOCK.read_bytes())["instances"]:
        if item["family"]!="rubikcube":
            continue
        path=Path("cases")/(item["gbd"]+".cnf")
        src=path.read_bytes()
        if hashlib.sha256(src).hexdigest()!=item["sha256"]:
            raise ValueError(path)
        a=[tuple(map(int,line.split()[:-1])) for line in src.splitlines()
           if line[:1] not in (b"p",b"c") and line.strip()]
        if len(a)!=item["m"]:
            raise ValueError("clause count")
        yield item,a


if __name__=="__main__":
    out={}
    for item,a in cases():
        run=subprocess.run(["./size"],input=" ".join(map(str,case(a))),text=True,
                           stdout=subprocess.PIPE,timeout=90,check=True)
        out[item["gbd"]]=json.loads(run.stdout)
        print(item["gbd"][:8],run.stdout,flush=True)
    Path("sizes.json").write_text(json.dumps(out,indent=2)+"\n")
