"""Collect the completed Linux controls and stream the proof and formula censuses."""
import json
from pathlib import Path
import subprocess

from .probes import BIN, CASES, ROOT, SMALL, BIG, SOLVERS, base, budget, sha


def collect(inspect):
    trials = []
    hashes, traces, production = {}, {}, {}
    for key, mode in SOLVERS + [(BIG, "cadical-lrat-20"), (BIG, "cadical-none-20")]:
        prefix = ROOT/f"{key}-{mode}"
        solver = json.loads(Path(f"{prefix}-solve.json").read_bytes())
        trials.append(solver)
        hashes[key] = CASES[key]["sha256"]
        if solver["status"] != "UNSAT_REPORTED" or mode.startswith("cadical-none"):
            continue
        drat = mode in ("kissat", "ae")
        action = "forward" if drat else "default"
        trials.append(json.loads(Path(f"{prefix}-{action}.json").read_bytes()))
        proof = prefix.with_suffix(".proof")
        if solver["bytes"] != proof.stat().st_size:
            raise ValueError(prefix)
        solver["sha256"] = sha(proof)
        if drat:
            traces[prefix.name] = json.loads(subprocess.check_output([inspect, "drat", proof]))
    for t in trials:
        t["limit"] = budget(t["mode"])
    for key in ("1d42a7c3", "ea5b47b3"):
        src = base.cnf(CASES[key]["gbd"])
        hashes[key] = sha(src)
        if hashes[key] != CASES[key]["sha256"]:
            raise ValueError(src)
        production[key] = json.loads(subprocess.check_output([inspect, "cnf", src]))
    return dict(inputs=hashes, binaries={k:sha(BIN[k]) for k in ("cadical","ae","kissat","drat","lrat")},
                trials=trials, drat=traces, production=production)


if __name__ == "__main__":
    print(json.dumps(collect(Path("inspect").resolve(strict=True)), indent=2))
