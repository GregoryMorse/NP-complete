"""Verified structural reruns on four now-retired cases, without CDCL fallback."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter
from np.native_sat import route
from np.benchmarks.atlas25.strict import check
from np.benchmarks.atlas26.replay import clauses
from .inputs import cases, HERE


def measure():
    out = dict(front=route.sha(route.FRONT), checker=route.sha(route.checker(True)), cases={})
    for key,case,path in cases():
        record = out["cases"][key] = dict(input=case["sha256"],trials=[])
        for i in range(3):
            with TemporaryDirectory(dir=".") as name:
                dest = Path(name)/"raw"
                t = route.solve(path,dest,backend="none",front_ms=8000,seconds=10)
                if t["status"]!="UNSAT" or t.get("certificate")!="LRAT":
                    raise ValueError(f"{key} did not verify")
                record["trials"].append(t)
                if i==0 and case["m"]<=300000:
                    proof = dest/"front/proof"
                    with proof.open("rb") as f:
                        if not any(b" d " in line for line in f):
                            f.seek(0)
                            start = perf_counter()
                            record["strict"] = check(clauses(path,case), f)
                            record["strict_s"] = perf_counter()-start
        if len({r["proof_sha256"] for r in record["trials"]})!=1:
            raise ValueError("unstable proof")
    return out


if __name__ == "__main__":
    print(json.dumps(measure(),indent=2))
