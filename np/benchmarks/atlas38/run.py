"""Frozen structural comparison on the remaining four 3.1 independent-set cases."""
import argparse
import json
from pathlib import Path
from random import Random

from np.benchmarks.atlas08.panel import cnf, get
from np.benchmarks.atlas37.run import BASELINE, WORK, route, sha, trial

HERE = Path(__file__).resolve().parent
SELECTION = HERE / "selection.json"
FRONT = "841190da29b22b0e6a27a0a40a695268d85d292424e0de4df646745b6be54ba5"
CONTROLLER = "5eb4b5314d3a187d183ea5d9db6215d6787ed4fa992b0ddc4a4c1f745fe444f7"
CHECKER = "bcfd9e63b3a05ded7198875dd31e7f5aaa6fb122d8dc133cdd06507b66520cb9"


def save(name, obj):
    with Path(name).open("x", newline="\n") as f:
        print(json.dumps(obj, indent=2), file=f)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    opt = parser.parse_args()
    prior = opt.baseline.resolve(strict=True)
    for path, digest in [(prior, BASELINE), (route.FRONT, FRONT),
                         (Path(route.__file__), CONTROLLER), (WORK / "lrat-check", CHECKER)]:
        if sha(path) != digest:
            raise ValueError(f"binary or controller drift in {path}")
    population = json.loads(SELECTION.read_bytes())["instances"]
    if len(population) != 4 or any(x["family"] != "independent-set" for x in population):
        raise ValueError("unexpected selection")
    cases = list(map(get, population))
    save("inputs.json", dict(selection=sha(SELECTION), instances=cases))
    seen = {}
    data = dict(front=FRONT, prior=BASELINE, manifest=sha(Path("inputs.json")),
                controller=CONTROLLER, checker=CHECKER, trials=[], replay=seen)
    rng = Random(188)
    for rep in range(3):
        rng.shuffle(cases)
        for case in cases:
            src = cnf(case["gbd"])
            if sha(src) != case["sha256"]:
                raise ValueError("input drift")
            arms = ["32", "33", "off"]
            rng.shuffle(arms)
            for arm in arms:
                exe = prior if arm == "32" else route.FRONT
                row = trial(src, case, arm, exe, seen)
                data["trials"].append(dict(**row, repeat=rep))
    save("fresh.json", data)


if __name__ == "__main__":
    main()
