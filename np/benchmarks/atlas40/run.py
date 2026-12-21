"""Run once, from an empty result directory, after publishing PLAN.md."""
import json
from pathlib import Path
from random import Random
import tempfile

from np.benchmarks.atlas39.regression import binaries, trial, NEW, OLD, CONTROL, CHECKER
from np.native_sat.build import WORK, sha
from .generate import cases


def main():
    engines = binaries()
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        pool = []
        for case, raw in cases():
            path = Path(tmp)/case["gbd"]
            with path.open("xb") as f:
                f.write(raw)
            pool.append((case,path))
        if len(pool) != 64:
            raise ValueError("population")
        lock = Path("graphs40.json")
        with lock.open("x") as f:
            print(json.dumps(dict(instances=[case for case,_ in pool]), indent=2), file=f)
        rng = Random(340189)
        rng.shuffle(pool)
        seen = {}
        out = dict(prior=OLD, front=NEW, checker=CHECKER, controller=CONTROL,
                   manifest=sha(lock), trials=[], replay=seen)
        for case, path in pool:
            if sha(path) != case["sha256"]:
                raise ValueError("input drift")
            arms = ["33","34"]
            rng.shuffle(arms)
            for arm in arms:
                out["trials"].append(trial(path,case,arm,engines[arm],seen))
        with Path("results40.json").open("x") as f:
            print(json.dumps(out, indent=2), file=f)


if __name__ == "__main__":
    main()
