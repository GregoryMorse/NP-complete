"""Single-use paired public structural frontend evaluation."""
from pathlib import Path
from random import Random
import json
from unittest.mock import patch
from tempfile import TemporaryDirectory

from np.benchmarks.atlas41.run import (
    WORK, route, sha, cnf, get, engines, NEW, OLD, CONTROL, CHECKER,
)

HERE = Path(__file__).resolve().parent


def write(path,value):
    with path.open("x") as f:
        print(json.dumps(value,indent=2),file=f)


def main():
    paths = engines()
    manifest = HERE/"selection.json"
    old = set(json.loads((HERE/"retired.json").read_bytes()))
    inputs = []
    for c in json.loads(manifest.read_bytes())["instances"]:
        row = dict(c, **{k:v for k,v in get({"gbd":c["gbd"]}).items() if k!="gbd"})
        if row["sha256"] in old:
            raise ValueError("repeated input")
        old.add(row["sha256"])
        inputs.append(row)
    lock = Path("inputs42.json")
    write(lock,dict(selection=sha(manifest),instances=inputs))
    rng = Random(350193)
    rng.shuffle(inputs)
    trials = []
    for c in inputs:
        src = cnf(c["gbd"])
        if sha(src)!=c["sha256"]:
            raise ValueError("input drift")
        arms = list(paths)
        rng.shuffle(arms)
        for arm in arms:
            with TemporaryDirectory(dir=WORK) as tmp, patch.dict(route.BINARIES,front=paths[arm]):
                result = route.solve(src,Path(tmp)/"job",backend="none",front_ms=100,
                                     seconds=8,proof_ms=1000)
                status = result["status"]
                if status not in ("UNKNOWN","TIMEOUT",c["result"].upper()):
                    raise ValueError((c["gbd"],arm,status))
                stage = result["stages"][0]
                stats = stage["stats"]
                trials.append(dict(gbd=c["gbd"],arm=arm,status=status,seconds=result["seconds"],
                                   check_seconds=result.get("check_seconds"),path=stats.get("path"),
                                   grants=[k for k in stats if k.endswith("_extension")],
                                   trace_bytes=result.get("trace_bytes"),proof=result.get("proof_sha256"),
                                   steps=stats.get("proof_steps"),fold=stats.get("rank_fold")))
        print(c["gbd"][:8],[(r["arm"],r["status"]) for r in trials[-2:]],flush=True)
    write(Path("results42.json"),dict(prior=OLD,front=NEW,controller=CONTROL,
                                       checker=CHECKER,lock=sha(lock),trials=trials))


if __name__=="__main__":
    main()
