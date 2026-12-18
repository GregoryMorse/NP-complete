"""Prespecified policy checks on previously used instances. No held-out inputs."""
import json
from pathlib import Path
import tempfile

from np.benchmarks.atlas06.cases import cases
from np.benchmarks.blind25.data import WORK, cnf
from np.native_sat.build import sha
from np.native_sat.rewrite.run import solve

SPECIAL = ("fpga-routing", "pigeon-hole", "relativized-pigeon-hole")


def trials():
    for case in cases():
        src = cnf(case["gbd"])
        if sha(src) != case["sha256"]:
            raise ValueError("input changed")
        configs = [("auto", "cadical", 0, {})]
        if case["family"] in SPECIAL:
            configs += [("auto", "kissat", i, {}) for i in (1, 2)]
            configs += [("adaptive", "cadical", i, {}) for i in range(3)]
        if case["family"] == SPECIAL[-1]:
            configs += [("adaptive", "cadical", 0, {"passes": p, "width": w})
                        for p, w in [(4,1), (5,1), (5,10)]]
        for mode, requested, seed, limits in configs:
            with tempfile.TemporaryDirectory(dir=WORK) as tmp:
                row = solve(src, Path(tmp)/"trial", mode, requested, seconds=3, seed=seed, **limits)
                if row["status"] in ("SAT", "UNSAT") and row["status"].lower()!=case["result"]:
                    raise ValueError("unexpected solve")
                yield dict(family=case["family"], gbd=case["gbd"], seed=seed, limits=limits, **row)


if __name__ == "__main__":
    print(json.dumps(list(trials()), indent=2))
