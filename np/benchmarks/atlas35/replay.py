"""Post-score attribution only. No output of this script affects a trial."""
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from np.benchmarks.atlas08.panel import cnf
from np.native_sat.bench import checker, verify_lrat, verify_model
from np.native_sat.build import sha
from .run import FRONT, PLAN, LOCK, OUT, identity
from np.benchmarks.atlas33.strict import clauses, check


def model(path, case, lines):
    with path.open("rb") as f:
        verify_model(f, lines)
    values = bytearray((case["n"]+7)//8)
    for line in lines:
        if line.startswith("v "):
            for lit in map(int, line.split()[1:]):
                if lit > 0:
                    values[(lit-1)//8] |= 1 << ((lit-1)%8)
    for row in clauses(path, case):
        if not any(bool(values[(abs(x)-1)//8] & (1 << ((abs(x)-1)%8))) == (x > 0) for x in row):
            raise ValueError("unsatisfied original clause")
    return values.hex()


def evaluate(path, case, version, prior):
    with TemporaryDirectory(dir=".") as scratch:
        proof = Path(scratch)/"proof"
        try:
            run = subprocess.run([FRONT[version], "--lrat", "--seed=0", path, proof],
                                 timeout=15, capture_output=True)
        except subprocess.TimeoutExpired:
            return dict(status="TIMEOUT")
        lines = run.stdout.decode("ascii").splitlines()
        status = {0:"UNKNOWN", 10:"SATISFIABLE", 20:"UNSATISFIABLE"}[run.returncode]
        if [line for line in lines if line.startswith("s ")] != ["s "+status]:
            raise ValueError("invalid answer")
        if not run.returncode:
            return dict(status="UNKNOWN")
        answer = "SAT" if run.returncode == 10 else "UNSAT"
        if case["result"] != answer.lower():
            raise ValueError("answer disagreement")
        route, = (line.split()[2] for line in lines if line.startswith("c path "))
        if run.returncode == 10:
            return dict(status=answer, path=route, assignment_le=model(path, case, lines))
        verify_lrat(path, proof)
        digest = sha(proof)
        result = dict(status=answer, path=route, proof=digest, size=proof.stat().st_size)
        if prior.get("proof") == digest:
            result["duplicate_of"] = "31"
        else:
            with proof.open("rb") as stream:
                result["strict"] = check(clauses(path, case), case["m"], stream)
        return result


def repeat(job):
    i, case, hits = job
    path = cnf(case["gbd"])
    if sha(path) != case["sha256"]:
        raise ValueError("input drift")
    record = dict(index=i, gbd=case["gbd"])
    for version in ("31", "30"):
        ans = evaluate(path, case, version, record.get("31", {}))
        for t in hits:
            if t["arm"].startswith(version+"-") and (
                ans["status"] != t["status"] or ans.get("proof") != t.get("proof_sha256")
                or ans.get("size") != t.get("trace_bytes")):
                raise ValueError((i, version, "answer not reproduced"))
        record[version] = ans
    return record


def replay():
    raw, inputs, plan = [json.loads(p.read_bytes()) for p in (OUT, LOCK, PLAN)]
    shard = inputs["shard"]
    if (identity() != plan or inputs["plan"] != sha(PLAN) or raw["lock"] != sha(LOCK)
            or raw["shard"] != shard or sha(checker(True)) != plan["binaries"]["lrat"]):
        raise ValueError("archive changed")
    jobs = []
    for i, case in zip(plan["shards"][shard], inputs["instances"], strict=True):
        hits = [t for t in raw["trials"] if t["index"] == i and t["status"] in ("SAT", "UNSAT")
                and t["engine"] == "front"]
        if hits:
            jobs.append((i, case, hits))
    with ProcessPoolExecutor(max_workers=3) as pool:
        return dict(measurements=sha(OUT), records=list(pool.map(repeat, jobs)))


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
