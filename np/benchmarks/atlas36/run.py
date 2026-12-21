"""Paired frontend regression on the retired Atlas 3.1 focus panel."""
from collections import Counter
import json
from pathlib import Path
from random import Random
import sys
import tempfile
from time import perf_counter
from unittest.mock import patch

from np.benchmarks.atlas08.panel import cnf
from np.benchmarks.atlas33.strict import check, clauses
from np.native_sat import route
from np.native_sat.build import WORK, sha

INPUTS = Path(__file__).parents[1]/"atlas35/inputs1.json"
PRIOR = "f086775ebefe748f6ab96265b2e261be6317141a0ba14f47952cfbff6410971e"
ARMS = {"31": 0, "32-off": 0, "32": 1000}


def sources():
    for case in json.loads(INPUTS.read_bytes())["instances"]:
        path = cnf(case["gbd"])
        if sha(path) != case["sha256"]:
            raise ValueError("input drift")
        yield case, path


def main():
    old = Path(sys.argv[1]).resolve(strict=True)
    if sha(old) != PRIOR:
        raise ValueError("expected the archived Atlas 3.1 Linux binary")
    data = dict(inputs=sha(INPUTS), prior=PRIOR, front=sha(route.FRONT),
                controller=sha(Path(route.__file__)), checker=sha(WORK/"lrat-check"),
                trials=[], replay={})
    rng = Random(184)
    pairs = list(sources())
    for rep in range(3):
        rng.shuffle(pairs)
        for case, src in pairs:
            arms = list(ARMS)
            rng.shuffle(arms)
            for arm in arms:
                with tempfile.TemporaryDirectory(dir=WORK) as tmp:
                    dest = Path(tmp)/"trial"
                    exe = old if arm == "31" else route.FRONT
                    with patch.dict(route.BINARIES, front=exe):
                        row = route.solve(src, dest, backend="none", front_ms=100,
                                          seconds=8, proof_ms=ARMS[arm])
                    stage, = row["stages"]
                    stats = stage["stats"]
                    item = dict(gbd=case["gbd"], repeat=rep, arm=arm, status=row["status"],
                                seconds=row["seconds"], path=stats.get("path"),
                                grants=[k for k in stats if k.endswith("_extension")])
                    data["trials"].append(item)
                    if row["status"] in ("UNKNOWN", "TIMEOUT"):
                        if (dest/"front").exists():
                            raise ValueError("incomplete trace retained")
                        continue
                    if row["status"].lower() != case["result"]:
                        raise ValueError("wrong answer")
                    markers = (dest/"front/answer").read_bytes().splitlines().count(b"c proof-ready")
                    if markers != int(arm != "31" and row["status"] == "UNSAT"):
                        raise ValueError("missing or premature proof marker")
                    item.update(checked=row["check_seconds"], marker=markers)
                    if row["status"] == "UNSAT":
                        digest = row["proof_sha256"]
                        item.update(sha256=digest, size=row["trace_bytes"], steps=stats["proof_steps"])
                        if digest not in data["replay"]:
                            start = perf_counter()
                            with (dest/"front/proof").open("rb") as stream:
                                replay = check(clauses(src, case), case["m"], stream)
                            replay.update(gbd=case["gbd"], seconds=perf_counter()-start)
                            data["replay"][digest] = replay
                        if data["replay"][digest]["gbd"] != case["gbd"]:
                            raise ValueError("unexpected proof reuse")
        print(rep, Counter((r["arm"],r["status"]) for r in data["trials"]), flush=True)
    with Path("regression.json").open("x") as f:
        json.dump(data, f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    main()
