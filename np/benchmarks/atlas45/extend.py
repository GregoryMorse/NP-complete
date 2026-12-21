"""Timed arithmetic comparison. Retain proven original consequences or expose fresh count bits."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import subprocess
import sys
import tempfile
from time import perf_counter as now

from .columns import Normalize, clauses
from .compare import JOIN, sha, cases, base, route, verify_lrat, capacity
from .inputs import MULTIPLIERS
from .target import trial


def export(norm,rows,folder,mode):
    # Keep every original clause. No projection or model repair is necessary.
    # Compact mode exports only checked table entries with original variables.
    retained=set()
    by_output=defaultdict(set)
    for x,y,a,b in norm.eqs:
        retained.update((a,b))
        if abs(x)<=norm.orig_n:
            by_output[y].add(x)
    allowed=[]
    seen={tuple(sorted(r)) for r in rows}
    for i,(r,h,d) in enumerate(norm.records,norm.m+1):
        if mode=="canonical":
            if d or i in retained:
                allowed.append(i)
        elif all(abs(x)<=norm.orig_n for x in r):
            key=tuple(sorted(r))
            if key not in seen:
                seen.add(key)
                allowed.append(i)
    high=norm.m+len(norm.records)
    ids=[*range(1,norm.m+1),*allowed]
    live=set(allowed)
    removed=[i for i in range(norm.m+1,high+1) if i not in live]
    prefix=folder/"prefix"
    norm.write(prefix)
    with prefix.open("a") as out:
        for i in range(0,len(removed),2048):
            print(high,"d",*removed[i:i+2048],0,file=out)
    with (folder/"ids").open("w") as out:
        print(len(ids),high,file=out)
        print(*ids,sep="\n",file=out)
    with (folder/"rewrite.cnf").open("w") as out:
        print("p cnf",norm.n if mode=="canonical" else norm.orig_n,len(ids),file=out)
        for r in rows:
            print(*r,0,file=out)
        for i in allowed:
            print(*norm.records[i-norm.m-1][0],0,file=out)
    return dict(exported=len(allowed),collision_groups=sum(len(v)>1 for v in by_output.values()),
                prefix=sha(prefix),rewrite=sha(folder/"rewrite.cnf"))


def run(i,arm,folder):
    c=cases[i]
    src=base.cnf(c["gbd"])
    if sha(src)!=c["sha256"]:
        raise ValueError("input drift")
    start=now()
    stop=start+base.SOLVE
    rows=list(clauses(src,c))
    out=subprocess.check_output(["./cuts",src],timeout=10)
    norm=Normalize(c["n"],rows)
    norm.orig_n=c["n"]
    norm.normalize([list(map(int,l.split())) for l in out.splitlines()])
    info=export(norm,rows,folder,arm)
    info["setup"]=now()-start
    job=folder/"backend"
    job.mkdir()
    status,_,_=route.attempt("cadical",folder/"rewrite.cnf",job,stop,0,proof_mode="text")
    if status=="UNSAT":
        subprocess.run([JOIN,"join",folder],timeout=max(0,stop-now()),check=True)
        info["seconds"]=now()-start
        if info["seconds"]>base.SOLVE:
            return dict(info,status="TIMEOUT")
        before=now()
        verify_lrat(src,folder/"prefix",timeout=base.CHECK)
        info.update(check_seconds=now()-before,certificate="LRAT",proof=sha(folder/"prefix"))
    elif status=="TIMEOUT":
        info["seconds"]=now()-start
    else:
        raise ValueError(status)
    return dict(info,status=status)


if __name__=="__main__":
    if sys.argv[1]=="worker":
        import os
        _,_,i,s,a,cpu=sys.argv
        os.sched_setaffinity(0,{int(cpu)})
        with tempfile.TemporaryDirectory(dir=".") as name:
            r=run(int(i),a,Path(name))
        print(json.dumps(dict(r,index=int(i),seed=int(s),arm=a,cpu=int(cpu),gbd=cases[int(i)]["gbd"])))
    else:
        capacity(2)
        def block(j):
            return [trial("np.benchmarks.atlas45.extend",MULTIPLIERS[j],0,a,54+j)
                    for a in ("tables","canonical")[::1-2*j]]
        with ThreadPoolExecutor(2) as pool:
            rs=[r for group in pool.map(block,range(2)) for r in group]
        base.base.save(Path("extend.json"),dict(source=sha(Path(__file__)),trials=rs))
