"""Small diagnostic. Measure residual CDCL time, excluding preprocessing."""
import argparse
import json
from pathlib import Path
from random import Random
import shutil
import subprocess
import tempfile
import time

from np.native_sat.bench import verify_model
from np.research.neon.support_cdcl import augment
from np.research.neon.support_census import CAP, REFERENCE, cnf, sha

FAMILIES = {"rooks", "sudoku", "planning", "argumentation", "p-center",
            "hamiltonian", "hamiltonian-cycle", "graph-isomorphism"}
LIMIT = 5


def kills(cg):
    fields = dict(line.split() for line in (cg/"memory.events").read_text().splitlines())
    return int(fields["oom_kill"])


def trial(original, added, prefix, tmp, use, seed, cg):
    proof = tmp/("extra.lrat" if use else "baseline.lrat")
    cmd = [REFERENCE/"cadical", "-q", "--no-binary", "--modelalllits", "--lrat",
           f"--seed={seed}", added if use else original, proof]
    before = kills(cg)
    start = time.perf_counter()
    try:
        p = subprocess.run(cmd, capture_output=True, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        return {"status": "OOM" if kills(cg)>before else "TIMEOUT", "seconds": LIMIT}
    elapsed = round(time.perf_counter()-start, 6)
    if kills(cg)>before:
        return {"status": "OOM", "seconds": elapsed}
    if elapsed > LIMIT:
        return {"status": "TIMEOUT", "seconds": LIMIT}
    if p.returncode == 10:
        verify_model(original.read_bytes(), p.stdout.decode("ascii").splitlines())
        return {"status": "SAT", "seconds": elapsed}
    if p.returncode != 20:
        raise RuntimeError(f"unexpected exit {p.returncode} {p.stderr[-200:]!r}")
    if use:
        combined = tmp/"combined.lrat"
        with combined.open("xb") as out:
            for path in (prefix, proof):
                with path.open("rb") as f:
                    shutil.copyfileobj(f, out)
        proof = combined
    replay = subprocess.run([REFERENCE/"lrat-check", original, proof], capture_output=True, timeout=300)
    if replay.returncode or b"c VERIFIED" not in replay.stdout.splitlines():
        raise ValueError(f"replay failed {replay.stdout[-480:]!r}")
    return {"status": "UNSAT", "seconds": elapsed, "proof": sha(proof)}


def run(census, proofs):
    group = Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    cg = Path("/sys/fs/cgroup") / group
    if not 0 <= CAP - int((cg/"memory.max").read_text()) < 4096 or int((cg/"memory.swap.max").read_text()):
        raise RuntimeError("expected bounded scope")
    rng = Random(6903)
    result = dict(census=sha(census), seconds=LIMIT, cap=CAP,
                  driver=sha(__file__), solver=sha(REFERENCE/"cadical"), records=[])
    for r in json.loads(census.read_bytes())["records"]:
        if r["family"] not in FAMILIES or not r.get("prefix_replay"):
            continue
        gbd = r["gbd"]
        src, prefix = cnf(gbd), proofs/(gbd+".lrat")
        if sha(src) != r["sha256"] or sha(prefix) != r["proof_sha256"]:
            raise ValueError(f"wrong input or unchecked prefix {gbd}")
        with tempfile.TemporaryDirectory(dir=".") as name:
            tmp = Path(name)
            added = tmp/"appended.cnf"
            augment(src, prefix, r["prefix_replay"]["steps"], added)
            # Extra seeds for both Hamiltonian inputs after observing a seed-0
            # timing difference. This is exploratory, with no new blind data.
            for seed in range(5 if r["family"] == "hamiltonian" else 1):
                row = dict(gbd=gbd, family=r["family"], seed=seed)
                trial_dir = tmp/str(seed)
                trial_dir.mkdir()
                for enabled in rng.sample([False, True], 2):
                    key = "augmented" if enabled else "original"
                    row[key] = trial(src, added, prefix, trial_dir, enabled, seed, cg)
                    print(gbd[:8], seed, key, row[key], flush=True)
                result["records"].append(row)
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("census", type=Path)
    p.add_argument("proofs", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    report = run(args.census, args.proofs)
    with args.output.open("x") as f:
        print(json.dumps(report, indent=2), file=f)
