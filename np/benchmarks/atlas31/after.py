"""One round of genuine CaDiCaL preprocessing, then measure the residual."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from time import perf_counter
from np.native_sat.build import WORK, EXE, sha
from .cases import cases, verified
from .census import BIN

CADICAL = WORK/("cadical"+EXE)
FLAGS = ["-q","-n","-P1","-c","0"]


def trial(row):
    src = verified(row)
    result = dict(gbd=row["gbd"],family=row["family"])
    with tempfile.TemporaryDirectory(dir=".") as name:
        target = Path(name)/"simplified.cnf"
        start = perf_counter()
        try:
            cp = subprocess.run([CADICAL,*FLAGS,"-o",target,src],
                                timeout=210,capture_output=True)
        except subprocess.TimeoutExpired:
            result["status"] = "limit"
            return result
        result.update(seconds=perf_counter()-start)
        if cp.returncode in (10,20):
            result["status"] = "preprocessor-answer"
        elif cp.returncode and b"bad_alloc" in cp.stderr:
            result["status"] = "memory"
        elif cp.returncode or not target.exists():
            raise ValueError((row["gbd"],cp.returncode,cp.stderr[-200:]))
        else:
            result.update(status="residual",sha256=sha(target))
            scan = subprocess.run([BIN,target],timeout=240,check=True,capture_output=True)
            result["up"],result["bve"] = map(json.loads,scan.stdout.splitlines())
        print(row["gbd"][:8],result["status"],result.get("up",{}).get("chosen"),
              file=sys.stderr,flush=True)
        return result


if __name__=="__main__":
    with ThreadPoolExecutor(max_workers=3) as pool:
        trials = list(pool.map(trial,cases()))
    print(json.dumps(dict(cadical=sha(CADICAL),binary=sha(BIN),flags=FLAGS,trials=trials),indent=2))
