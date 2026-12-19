"""Bounded decoder and recognition controls. Use the pinned Linux builds."""
from hashlib import sha256
import json
from pathlib import Path
import tempfile
from time import perf_counter as clock

from np.benchmarks.atlas08 import run as base
from np.benchmarks.atlas20.probes import CASES
from np.native_sat import route
from np.tests.test_native_binary_hall import instance, encode

KEY="fa5c6d67"
OLD=Path("rr156/atlas-front")
NEW=route.FRONT


def cases():
    case=CASES[KEY]
    path=base.cnf(case["gbd"])
    if route.sha(path)!=case["sha256"]:
        raise ValueError(KEY)
    yield KEY,path.read_bytes()
    for b,k,x,prune,seed in ((5,22,True,False,23),(6,64,False,False,0),
                              (6,64,True,False,0),(8,64,True,True,None),
                              (8,64,True,False,12)):
        name=f"b{b}-k{k}-"+("diff" if x else "direct")+("-prefix" if prune else "")
        yield name,encode(*instance(b,k,x,prefix=prune),seed=seed)


def trial(src, root, engine):
    route.BINARIES["front"]=engine
    root.mkdir()
    t=clock()
    status,end,stats=route.attempt("front",src,root,t+10,0)
    row=dict(status=status,seconds=end-t,stats=stats)
    if status=="UNSAT":
        proof=root/"proof"
        t=clock()
        route.verify_lrat(src,proof,timeout=60)
        row.update(verified=True,check_s=clock()-t,proof_bytes=proof.stat().st_size,
                   digest=route.sha(proof))
        with proof.open("rb") as f:
            if sum(1 for _ in f)!=stats["proof_steps"]:
                raise RuntimeError("incorrect accounting")
    elif status!="UNKNOWN":
        raise RuntimeError(row)
    return row


def run():
    data=[]
    for name,cnf in cases():
        with tempfile.TemporaryDirectory(dir=".") as d:
            src=Path(d)/"input.cnf"
            src.write_bytes(cnf)
            trials=[]
            for j in range(3 if name==KEY else 1):
                r=trial(src,Path(d)/str(j),NEW)
                if name=="b8-k64-diff":
                    if r["status"]!="UNKNOWN":
                        raise RuntimeError("expected preflight limit")
                elif r["stats"].get("path")!="binary-hall":
                    raise RuntimeError((name,r))
                trials.append(r)
            entry=dict(case=name,sha256=sha256(cnf).hexdigest(),trials=trials)
            if name==KEY:
                entry["earlier"]=trial(src,Path(d)/"previous",OLD)
            data.append(entry)
            print(name,round(r["seconds"],4),r["stats"]["proof_steps"],flush=True)
    return dict(front=route.sha(NEW),previous=route.sha(OLD),checker=route.sha(route.checker(True)),cases=data)


if __name__=="__main__":
    base.save(Path("binaryhall.json"),run())
