"""Run the two-stage structural census on retired inputs, without CDCL."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import time

from .cases import cases, verified

BIN = Path("pocket-scan").resolve()


def trial(row):
    path = verified(row)
    start = time.perf_counter()
    res = subprocess.run([BIN,path],capture_output=True,timeout=240)
    if res.returncode:
        raise RuntimeError((row["gbd"],res.returncode,res.stderr[-200:]))
    up,bve = map(json.loads,res.stdout.splitlines())
    print(row["gbd"][:8],row["family"],up["chosen"],bve["chosen"],
          bve["distinct_units"],bve["new_bins"],bve["saved_vars"],file=sys.stderr,flush=True)
    return dict(gbd=row["gbd"],family=row["family"],sha256=row["sha256"],
                up=up,bve=bve,seconds=time.perf_counter()-start)


if __name__=="__main__":
    with ThreadPoolExecutor(max_workers=3) as pool:
        trials = list(pool.map(trial,cases()))
    print(json.dumps(dict(binary=sha256(BIN.read_bytes()).hexdigest(),trials=trials),indent=2))
