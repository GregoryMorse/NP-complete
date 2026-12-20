"""Post-score structural replay. Never used to select cases or award solves."""
import json
from pathlib import Path
import subprocess
import tempfile

from np.benchmarks.atlas08.panel import cnf
from np.benchmarks.atlas25.strict import check
from np.benchmarks.atlas26.replay import clauses
from np.benchmarks.atlas27.bound import study
from np.native_sat.bench import checker, verify_lrat
from np.native_sat.build import sha
from np.native_sat.route import FRONT

MIDDLE = Path("middle/np/tmp/native-sat-v1/atlas-front")


def evaluate(path, case, program):
    with tempfile.TemporaryDirectory(dir=".") as scratch:
        proof = Path(scratch)/"proof"
        r = subprocess.run([program, "--lrat", "--seed=0", path, proof],
                           capture_output=True, timeout=30)
        if r.returncode == 0 and b"s UNKNOWN" in r.stdout:
            return dict(status="UNKNOWN")
        if r.returncode == 10:
            lits = [int(x) for line in r.stdout.splitlines() if line.startswith(b"v ")
                    for x in line.split()[1:]]
            n = case["n"]
            if not lits or lits[-1] or sorted(map(abs, lits[:-1])) != list(range(1, n+1)):
                raise ValueError("not a total assignment")
            true = set(lits[:-1])
            if any(true.isdisjoint(row) for row in clauses(path, case)):
                raise ValueError("false original clause")
            bits = bytearray((n+7)//8)
            for x in true:
                if x > 0:
                    bits[(x-1)//8] |= 1 << ((x-1)%8)
            return dict(status="SAT", assignment_le=bits.hex())
        if r.returncode != 20:
            raise ValueError((r.returncode, r.stdout[:200]))
        verify_lrat(path, proof)
        record = dict(status="UNSAT", proof=sha(proof), size=proof.stat().st_size)
        if case["m"] > 1_100_000 or record["size"] > 150_000_000:
            record["skip"] = "size"
        else:
            with proof.open("rb") as stream:
                if any(b" d " in line for line in stream):
                    record["skip"] = "deletion"
                else:
                    stream.seek(0)
                    record["strict"] = check(clauses(path, case), stream)
        return record


def replay():
    raw, inputs, plan = [json.loads(Path(f"{p}.json").read_bytes())
                         for p in ("measurements", "inputs", "freeze")]
    shard = inputs["shard"]
    if (raw["lock"] != sha(Path("inputs.json")) or inputs["plan"] != sha(Path("freeze.json"))
            or raw["shard"] != shard or sha(FRONT) != plan["binaries"]["27"]
            or sha(checker(True)) != plan["binaries"]["lrat"]):
        raise ValueError("unrecognized receipts")
    result = dict(measurements=sha(Path("measurements.json")), records=[])
    if shard == 1:
        result["middle"] = sha(MIDDLE)
        if result["middle"] != json.loads(Path("np/benchmarks/atlas27/results.json").read_bytes())["front"]:
            raise ValueError("Atlas 2.6 binary changed")
    for i, case in zip(plan["shards"][shard], inputs["instances"], strict=True):
        hits = [t for t in raw["trials"] if t["index"] == i and t["arm"].startswith("27-")
                and t["status"] in ("SAT","UNSAT") and t["engine"] == "front"]
        if not hits and not shard:
            continue
        path = cnf(case["gbd"])
        if sha(path) != case["sha256"]:
            raise ValueError("input changed")
        rec = dict(index=i, gbd=case["gbd"])
        if hits:
            answer = rec["27"] = evaluate(path, case, FRONT)
            for t in hits:
                if (answer["status"] != t["status"] or answer.get("proof") != t.get("proof_sha256")
                        or answer.get("size") != t.get("trace_bytes")):
                    raise ValueError("frontend result was not reproduced")
        if shard:
            rec["26"] = evaluate(path, case, MIDDLE)
            if case["family"] == "sliding-puzzle":
                try:
                    rec["potential"] = study(clauses(path, case))
                except (ValueError, KeyError, IndexError):
                    rec["unsupported"] = True
        result["records"].append(rec)
    return result


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
