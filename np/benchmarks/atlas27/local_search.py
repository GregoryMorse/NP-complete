"""Fixed post-study domain-search diagnostic without proof or fallback credit."""
from pathlib import Path
import json
import subprocess
from time import perf_counter
from np.native_sat.bench import verify_model
from np.native_sat.build import sha
from .inputs import cases


def trial(path, seed):
    start = perf_counter()
    p = subprocess.run(["./domains", path, str(seed), "200000"],capture_output=True, timeout=30)
    elapsed = perf_counter()-start
    if p.returncode not in (0,10):
        raise RuntimeError(p.returncode,p.stderr)
    domains, violations, step = map(int,p.stderr.split())
    row = dict(seed=seed, seconds=elapsed, domains=domains,
               violations=violations, first_best=step)
    if p.returncode==10:
        lines = p.stdout.decode("ascii").splitlines()
        with path.open("rb") as f:
            verify_model(f,lines)
        row["bits"] = hex(sum(1<<(int(x)-1) for x in lines[-1].split()[1:] if int(x)>0))
    elif not violations or p.stdout:
        raise RuntimeError("unverified result")
    return row


if __name__=="__main__":
    data = {}
    for key in ("eb8a25e0","bd3f31c8"):
        src = Path("cases")/(key+".cnf")
        if sha(src)!=cases()[key]["sha256"]:
            raise ValueError("input changed")
        data[key] = [trial(src,seed) for seed in range(5)]
    print(json.dumps(data,indent=2))
