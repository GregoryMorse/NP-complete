"""Retest the two unscored factor outputs, keeping the original run intact."""
from pathlib import Path
import tempfile
import json
import sys
from time import perf_counter
from np.native_sat.route import attempt
from np.native_sat.bench import verify_lrat,verify_model
from np.native_sat.rewrite.factor import order_rat,project_model
from .inspect_cnf import PANEL,cnf,sha


def audit(i):
    name=("or_randxor","cardinality-constraints")[i]
    c=next(r for r in json.loads((PANEL/f"inputs{i}.json").read_bytes())["instances"] if r["family"]==name)
    src=cnf(c["gbd"])
    if sha(src)!=c["sha256"]:
        raise ValueError("input changed")
    with tempfile.TemporaryDirectory() as tmp:
        job=Path(tmp)
        start=perf_counter()
        status,end,_=attempt("cadical",src,job,start+60,0,options=["--factor=true"])
        fixed=job/"fixed"
        row=dict(family=name,status=status,solve=end-start)
        if status=="UNSAT":
            row["raw"]=sha(job/"proof")
            row["changed"]=order_rat(job/"proof",fixed)
            checked=perf_counter()
            verify_lrat(src,fixed,timeout=300)
        elif status=="SAT":
            project_model(src,job/"answer",fixed)
            checked=perf_counter()
            with src.open("rb") as f:
                verify_model(f,fixed.read_text().splitlines())
        else:
            raise RuntimeError(status)
        row.update(check=perf_counter()-checked,sha256=sha(fixed),bytes=fixed.stat().st_size)
        return row


if __name__=="__main__":
    print(json.dumps(audit(int(sys.argv[1])),indent=2))
