"""Post-score diagnostics of the two failed factor=true validations."""
import json
from pathlib import Path
import tempfile
from time import perf_counter
import sys
from .inspect_cnf import PANEL,cnf,sha
from np.native_sat.bench import verify_lrat,verify_model
from np.native_sat.route import attempt


def check(i):
    name=("or_randxor","cardinality-constraints")[i]
    c=next(r for r in json.loads((PANEL/f"inputs{i}.json").read_bytes())["instances"] if r["family"]==name)
    src=cnf(c["gbd"])
    if sha(src)!=c["sha256"]:
        raise ValueError("input changed")
    with tempfile.TemporaryDirectory() as tmp:
        job=Path(tmp)
        start=perf_counter()
        status,end,_=attempt("cadical",src,job,start+60,0,options=["--factor=true"])
        result=dict(family=name,status=status,seconds=end-start)
        if status=="SAT":
            vals=[int(x) for l in (job/"answer").read_text().splitlines() if l.startswith("v ")
                  for x in l.split()[1:]]
            keep=[x for x in vals if abs(x)<=c["n"]]
            assert vals[-1]==0 and len(set(map(abs,vals)))==len(vals)
            with src.open("rb") as f:
                verify_model(f,["v "+" ".join(map(str,keep))])
            result.update(variables=c["n"],extra=len(vals)-len(keep),projected=True)
        if status=="UNSAT":
            trace=job/"proof"
            result.update(proof_sha256=sha(trace),proof_bytes=trace.stat().st_size)
            try:
                verify_lrat(src,trace)
                result["verified"]=True
            except ValueError:
                result["verified"]=False
                with trace.open() as f:
                    result["sample"]=[l[:300].strip() for j,l in enumerate(f,1) if 54394<=j<=54398 or l.startswith("54396 ")][:8]
        return result


if __name__=="__main__":
    print(json.dumps(check(int(sys.argv[1])),indent=2))
