"""Post-score completion diagnostic. Only the two unsuccessful grants."""
from pathlib import Path
import tempfile
from unittest.mock import patch
import json

from np.benchmarks.atlas41.run import WORK, engines, route, cnf, sha


def main():
    binaries = engines()
    frozen = json.loads(Path("results42.json").read_bytes())
    inputs = {x["gbd"]:x for x in json.loads(Path("inputs42.json").read_bytes())["instances"]}
    trials = []
    for r in frozen["trials"]:
        if not (r["grants"] and r["status"]=="TIMEOUT"):
            continue
        if r["grants"]!=["proof_extension"]:
            raise ValueError("unplanned diagnostic")
        g,arm = r["gbd"],r["arm"]
        src = cnf(g)
        if sha(src)!=inputs[g]["sha256"]:
            raise ValueError("input drift")
        with tempfile.TemporaryDirectory(dir=WORK) as tmp, patch.dict(route.BINARIES,front=binaries[arm]):
            result = route.solve(src,Path(tmp)/"diag",backend="none",front_ms=100,
                                 seconds=15,proof_ms=12000)
            if result["status"].lower()!=inputs[g]["result"]:
                raise ValueError("no verified result")
            stats = result["stages"][0]["stats"]
            trials.append(dict(gbd=g,arm=arm,path=stats["path"],status=result["status"],
                               steps=stats["proof_steps"],seconds=result["seconds"],
                               check_seconds=result["check_seconds"],trace_bytes=result["trace_bytes"],
                               proof=result["proof_sha256"]))
    with Path("diagnostic42.json").open("x") as f:
        print(json.dumps(trials,indent=2),file=f)


if __name__=="__main__":
    main()
