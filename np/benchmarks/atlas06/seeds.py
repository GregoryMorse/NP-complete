"""Post-selection seed sensitivity on the two affected families only."""
import json
from pathlib import Path
import random
import sys
import tempfile

from np.benchmarks.blind25.data import WORK, cnf
from np.native_sat.build import sha
from np.native_sat.rewrite import run
from .ablate import cases, LIMITS, sources

FAMILIES = ("purdom-instances", "set-covering")
MODES = ("stock", "bva", "sbva")
JOBS = [(f, b, seed) for seed in range(1, 5) for f in FAMILIES for b in ("cadical", "kissat")]


def worker(i):
    family, backend, seed = JOBS[i]
    case = next(c for c in cases() if c["family"] == family)
    src = cnf(case["gbd"])
    if sha(src) != case["sha256"]:
        raise ValueError("input changed")
    modes = list(MODES)
    random.Random(int(case["gbd"], 16)+seed).shuffle(modes)
    rows = []
    for mode in modes:
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            row = run.solve(src, Path(tmp)/"trial", mode, backend, **dict(LIMITS, seed=seed))
            if row["status"] not in ("TIMEOUT", "CHECK_TIMEOUT") and row["status"].lower() != case["result"]:
                raise RuntimeError(row)
            rows.append(dict(family=family, seed=seed, **row))
    (WORK/f"seeds06-{i}.json").write_text(json.dumps(rows))


if __name__ == "__main__":
    if sys.argv[1] == "collect":
        records = [r for i in range(len(JOBS))
                   for r in json.loads((WORK/f"seeds06-{i}.json").read_bytes())]
        print(json.dumps(dict(records=records, sources=sources(), driver=sha(Path(__file__))), indent=2))
    else:
        worker(int(sys.argv[1]))
