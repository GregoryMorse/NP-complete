"""Unscored cutoff sensitivity checks. The archived trials are read only."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from . import run


def trial(job):
    i, arm, cpu = job
    cmd = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={run.MEMORY}",
           "-p", "MemorySwapMax=0", "-p", "OOMPolicy=continue", "--", "nice", "-n", "15",
           sys.executable, "-B", "-m", "np.benchmarks.atlas35.cutoff", str(i), arm, str(cpu)]
    return json.loads(subprocess.check_output(cmd, timeout=360))


def main():
    raw = json.loads(run.OUT.read_bytes())
    lock = json.loads(run.LOCK.read_bytes())
    if (run.identity() != json.loads(run.PLAN.read_bytes()) or raw["lock"] != run.sha(run.LOCK)
            or lock["plan"] != run.sha(run.PLAN)):
        raise RuntimeError("archive drift")
    if len(sys.argv)>1:
        run.SOLVE = 90
        print(json.dumps(run.worker(int(sys.argv[1]), sys.argv[2], int(sys.argv[3]))))
        return
    cases = {c["gbd"][:8]:c for c in lock["instances"]}

    def source(key):
        case = cases[key]
        path = run.cnf(case["gbd"])
        if run.sha(path) != case["sha256"]:
            raise RuntimeError("input drift")
        return path

    run.base.capacity()
    if raw["shard"] == 0:
        jobs = []
        for key,engine in [("df4c86b3","kissat"),("e47586f8","cadical")]:
            source(key)
            i, = [j for j,c in enumerate(run.CASES) if c["gbd"]==cases[key]["gbd"]]
            for prefix in ("","30-","31-"):
                jobs.append((i,prefix+engine,54+len(jobs)))
        with ThreadPoolExecutor(len(jobs)) as pool:
            rows = list(pool.map(trial, jobs))
    else:
        path = source("eaf2f080")
        rows = []
        for _ in range(3):
            with tempfile.TemporaryDirectory(dir=".") as scratch:
                r = run.route.solve(path,Path(scratch)/"case",backend="none",
                                    front_ms=600,seconds=1,seed=0,check_seconds=180,
                                    binary_ms=0,support_ms=0,planning_ms=0)
                rows.append(dict(r,gbd=cases["eaf2f080"]["gbd"]))
    print(json.dumps(dict(measurements=run.sha(run.OUT), script=run.sha(Path(__file__)),
                          concurrent=raw["shard"]==0, trials=rows), indent=2))


if __name__ == "__main__":
    main()
