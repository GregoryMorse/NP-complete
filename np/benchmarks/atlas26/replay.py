"""Regenerate small structural proofs after scoring and replay with the Python checker."""
import json
from pathlib import Path
import subprocess
import tempfile

from np.benchmarks.atlas08.panel import cnf
from np.benchmarks.atlas25.strict import check
from np.native_sat.build import sha
from np.native_sat.route import FRONT


def clauses(path, case):
    rows, buf = [], []
    with path.open("rb") as f:
        for line in f:
            if not line.strip() or line.lstrip().startswith((b"c", b"p")):
                continue
            for literal in map(int, line.split()):
                if literal:
                    buf.append(literal)
                else:
                    rows.append(tuple(buf))
                    buf.clear()
    if buf or len(rows) != case["m"]:
        raise ValueError("invalid input rows")
    return rows


def replay():
    raw = json.loads(Path("measurements.json").read_bytes())
    inputs = json.loads(Path("inputs.json").read_bytes())
    plan = json.loads(Path("freeze.json").read_bytes())
    if (raw["lock"] != sha(Path("inputs.json")) or inputs["plan"] != sha(Path("freeze.json"))
            or sha(FRONT) != plan["binaries"]["25"]):
        raise ValueError("historical run or binary changed")
    hits = {}
    for trial in raw["trials"]:
        if (trial["arm"].startswith("25-") and trial["status"]=="UNSAT"
                and trial["engine"]=="front"):
            hits.setdefault(trial["index"],set()).add(trial["proof_sha256"])
    records = []
    for i, hashes in sorted(hits.items()):
        case = inputs["instances"][i]
        path = cnf(case["gbd"])
        if sha(path) != case["sha256"]:
            raise ValueError("input changed")
        record = {"gbd":case["gbd"], "proofs":sorted(hashes)}
        records.append(record)
        if case["m"] > 1_100_000:
            record["skip"] = "input size"
            continue
        with tempfile.TemporaryDirectory(dir=".") as scratch:
            proof = Path(scratch)/"proof"
            run = subprocess.run([FRONT, "--lrat", "--seed=0", path, proof],
                                 capture_output=True, timeout=15)
            if run.returncode != 20 or {sha(proof)} != hashes:
                raise ValueError("refutation was not reproduced")
            if proof.stat().st_size > 40_000_000:
                record["skip"] = "proof size"
                continue
            with proof.open("rb") as f:
                if any(b" d " in line for line in f):
                    record["skip"] = "deletion"
                    continue
                f.seek(0)
                record["verified"] = check(clauses(path, case), f)
    return dict(measurements=sha(Path("measurements.json")), records=records)


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
