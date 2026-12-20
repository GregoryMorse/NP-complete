"""Post-study timing control, separate from the nine-arm score."""
from concurrent.futures import ThreadPoolExecutor
import json
import subprocess
import sys

from . import run


def trial(arm, cpu):
    cmd = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={run.MEMORY}",
           "-p", "MemorySwapMax=0", "-p", "OOMPolicy=continue", "--", "nice", "-n", "15",
           sys.executable, "-B", "-m", "np.benchmarks.atlas26.cutoff", arm, str(cpu)]
    return json.loads(subprocess.check_output(cmd, timeout=360))


if __name__ == "__main__":
    index = next(i for i,c in enumerate(run.CASES) if c["gbd"].startswith("73ef1e87"))
    if run.identity() != json.loads(run.PLAN.read_bytes()):
        raise RuntimeError("original plan changed")
    raw = json.loads(run.OUT.read_bytes())
    lock = json.loads(run.LOCK.read_bytes())
    case = lock["instances"][index]
    if (raw["lock"] != run.sha(run.LOCK) or lock["plan"] != run.sha(run.PLAN)
            or run.sha(run.cnf(case["gbd"])) != case["sha256"]):
        raise RuntimeError("input drift")
    run.SOLVE = 90
    if len(sys.argv)>1:
        print(json.dumps(run.worker(index, sys.argv[1], int(sys.argv[2]))))
    else:
        with ThreadPoolExecutor(3) as pool:
            rows = list(pool.map(trial, ("ae","20-ae","25-ae"), (54,55,56)))
        print(json.dumps(dict(measurements=run.sha(run.OUT), seconds=run.SOLVE,
                              concurrent=True, trials=rows), indent=2))
