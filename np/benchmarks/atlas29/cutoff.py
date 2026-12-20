"""Post-study timing control, separate from the seven-arm score."""
from concurrent.futures import ThreadPoolExecutor
import json
import subprocess
import sys

from . import run


def trial(arm, cpu):
    cmd = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={run.MEMORY}",
           "-p", "MemorySwapMax=0", "-p", "OOMPolicy=continue", "--", "nice", "-n", "15",
           sys.executable, "-B", "-m", "np.benchmarks.atlas29.cutoff", arm, str(cpu)]
    return json.loads(subprocess.check_output(cmd, timeout=360))


if __name__ == "__main__":
    if run.identity() != json.loads(run.PLAN.read_bytes()):
        raise RuntimeError("original plan changed")
    raw = json.loads(run.OUT.read_bytes())
    lock = json.loads(run.LOCK.read_bytes())
    shard = lock["shard"]
    prefix, arms = [("a33d32bb", ("ae","27-ae")),
                    ("5584cc46", ("cadical","25-cadical","27-cadical"))][shard]
    case, = [c for c in lock["instances"] if c["gbd"].startswith(prefix)]
    index = run.CASES.index(next(c for c in run.CASES if c["gbd"] == case["gbd"]))
    if (raw["lock"] != run.sha(run.LOCK) or lock["plan"] != run.sha(run.PLAN)
            or run.sha(run.cnf(case["gbd"])) != case["sha256"]):
        raise RuntimeError("input drift")
    run.SOLVE = 90
    if len(sys.argv)>1:
        print(json.dumps(run.worker(index, sys.argv[1], int(sys.argv[2]))))
    else:
        with ThreadPoolExecutor(len(arms)) as pool:
            rows = list(pool.map(trial, arms, range(54,54+len(arms))))
        print(json.dumps(dict(measurements=run.sha(run.OUT), seconds=run.SOLVE,
                              concurrent=True, trials=rows), indent=2))
