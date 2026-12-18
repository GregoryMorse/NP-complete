"""Separate, unscored frontend run on seven retired Atlas 1.1 inputs."""
import json
from pathlib import Path
import tempfile
import time

from np.benchmarks.atlas08 import panel as old
from np.native_sat import route
from np.native_sat.bench import verify_lrat, verify_model
from np.native_sat.build import sha
from np.native_sat.rewrite.run import screen
from .run import frozen

PREFIXES = {"0ec6bf97","35e0b5a1","727ebce9","1fb646d2","4aab4f95","0d082b8f","28dcc411"}


def diagnose(c):
    src=old.cnf(c["gbd"])
    if sha(src)!=c["sha256"]:
        raise ValueError("input changed")
    result=dict(gbd=c["gbd"],family=c["family"])

    with tempfile.TemporaryDirectory() as work:
        root=Path(work)
        limit,_=screen(src)
        start=time.perf_counter()
        status,end,stats=route.attempt("front",src,root,start+limit,0)
        result.update(status=status,seconds=end-start,cap=limit)
        if stats:
            result.update(path=stats["path"],counts={k:stats[k] for k in (
                "clique","capacity","lifted","hall","rank","proof_steps","projected",
                "modulus","twins","groups","columns","bounds")})
        if status in ("SAT","UNSAT"):
            if status.lower()!=c["result"]:
                raise ValueError("wrong answer")
            check=time.perf_counter()
            cert=root/("proof" if status=="UNSAT" else "answer")
            if status=="UNSAT":
                verify_lrat(src,cert,timeout=60)
                result["certificate"]="LRAT"
            else:
                with src.open("rb") as cnf,cert.open() as answer:
                    verify_model(cnf,(line.rstrip() for line in answer))
                result["certificate"]="model"
            result.update(check_s=time.perf_counter()-check,sha256=sha(cert),bytes=cert.stat().st_size)
    print(c["family"],status,result.get("path"),flush=True)
    return result


if __name__=="__main__":
    frozen()
    root=Path(__file__).parent.parent/"atlas11"
    cases=[x for i in [0,1] for x in json.loads((root/f"inputs{i}.json").read_bytes())["instances"]
           if x["gbd"][:8] in PREFIXES]
    if len(cases)!=len(PREFIXES):
        raise RuntimeError("retired selection changed")
    for x in cases:
        if not old.cnf(x["gbd"]).is_file():
            old.get({k:x[k] for k in ("gbd","filename","isohash","family","result")})
    data=[diagnose(c) for c in cases]
    Path("retired12.json").write_text(json.dumps(data,indent=2)+"\n")
