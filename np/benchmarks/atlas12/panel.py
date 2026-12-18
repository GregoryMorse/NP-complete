"""One held-out Main 2026 panel selected from metadata only, before download."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import sys

from np.benchmarks.atlas08 import panel as old
from np.benchmarks.atlas11 import panel as previous_panel
from np.native_sat.build import sha

HERE=Path(__file__).resolve().parent
EXCLUDE=previous_panel.EXCLUDE | {"xor-shifting", "multiplier-circuit-miters",
                                 "multiplier-circuits", "multiplier-equivalence-checking"}


def rank(x):
    return sha256(("atlas12-v1/"+x).encode()).hexdigest()


def select(previous,current):
    history=old.table(previous,old.SNAPSHOT)
    retired=[x for panel in (old,previous_panel.previous_panel,previous_panel)
             for i in (0,1) for x in panel.cases(i)]
    ids={x[0] for x in history}|{x["gbd"] for x in retired}
    iso={x[1] for x in history}|{x["isohash"] for x in retired}
    pool={}
    for gbd,h,family,_,result,*_,name,track in old.table(current,old.CURRENT):
        if gbd in ids or h in iso or family in EXCLUDE or result not in ("sat","unsat"):
            continue
        if not h or "main_2026" not in track or len(gbd)!=32 or not all(c in "0123456789abcdef" for c in gbd):
            raise ValueError("unexpected record")
        pool.setdefault(family,[]).append(dict(gbd=gbd,isohash=h,family=family,
                                               result=result,filename=name.split(",")[0]))
    rows=[]
    quota={"sat":10,"unsat":10}
    for _ in range(3):
        def available(f):
            return [x for x in pool[f] if x["isohash"] not in iso and quota[x["result"]]]
        for f in sorted(pool,key=lambda f:(len({x["result"] for x in available(f)}),rank(f))):
            if not available(f):
                continue
            x=min(available(f),key=lambda x:(-quota[x["result"]],rank(x["gbd"])))
            quota[x["result"]]-=1
            rows.append(x)
            iso.add(x["isohash"])
    if any(quota.values()):
        raise RuntimeError("unfilled strata")
    return dict(previous=old.SNAPSHOT,current=old.CURRENT,retired=sha(old.HERE/"selection.json"),
                retired10=sha(previous_panel.previous_panel.HERE/"selection.json"),
                retired11=sha(previous_panel.HERE/"selection.json"),excluded=sorted(EXCLUDE),source="https://benchmark-database.de/?context=cnf&track=main_2026",
                instances=sorted(rows,key=lambda x:rank(x["gbd"])))


def cases(shard):
    return json.loads((HERE/"selection.json").read_bytes())["instances"][shard::2]


def lock(shard):
    from .run import frozen
    frozen()
    with ThreadPoolExecutor(4) as pool:
        rows=list(pool.map(old.get,cases(shard)))
    data=dict(selection=sha(HERE/"selection.json"),instances=rows)
    path=HERE/f"inputs{shard}.json"
    if path.exists():
        if json.loads(path.read_bytes())!=data:
            raise ValueError("inputs changed")
    else:
        path.write_text(json.dumps(data,indent=2)+"\n")


if __name__=="__main__":
    if sys.argv[1]=="select":
        data=select(*map(Path,sys.argv[2:]))
        with (HERE/"selection.json").open("x",newline="\n") as f:
            print(json.dumps(data,indent=2),file=f)
    elif sys.argv[1]=="lock":
        lock(int(sys.argv[2]))
