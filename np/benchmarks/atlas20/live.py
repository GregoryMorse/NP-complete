"""Short conflict-budget feasibility probe on the retired long-panel misses."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
import time

from .probes import CASES, base, sha
from np.native_sat import route

KEYS = ("03a43a7e","1ce81dbb","fa5c6d67","f08b3567","d8fa4265","19c6a291","2b60f9be","4e366e72")
MODES = {"plain":["--plain"], "observe0":["--observer","--depth=0"], "root":["--depth=0"],
         "observe4":["--observer"], "guarded":[], "guarded100":["--cap-us=100000"]}
EXE = route.WORK/"atlas-live"
CONFLICTS = 205000
SECONDS = 20


def attempt(k, mode, cpu):
    src = base.cnf(CASES[k]["gbd"])
    with tempfile.TemporaryDirectory() as name:
        dest = Path(name)/"proof"
        cmd = ["systemd-run","--user","--scope","-q","-p","MemoryMax=2000000000",
               "-p","MemorySwapMax=0","--","taskset","-c",str(cpu),"nice","-n","15",
               "timeout","-s","KILL",str(SECONDS),EXE,*MODES[mode],f"--stop={CONFLICTS}",src,dest]
        start = time.monotonic()
        result = subprocess.run(cmd, capture_output=True, timeout=SECONDS+30)
        case = dict(key=k,mode=mode,cpu=cpu,elapsed=time.monotonic()-start,
                    code=result.returncode, bytes=dest.stat().st_size if dest.exists() else 0)
        lines = result.stdout.decode().splitlines()
        for line in lines:
            if line.startswith("c mode "):
                fields = line.split()[3:]
                case.update(zip(fields[::2],map(int,fields[1::2]),strict=True))
        case["hooks"] = [s for s in lines if s.startswith("c hook ")]
        if result.returncode==20 and "s UNSATISFIABLE" in lines:
            route.verify_lrat(src,dest,timeout=60)
            case.update(status="VERIFIED",sha256=sha(dest))
        elif result.returncode==0 and "s UNKNOWN" in lines:
            case.update(status="UNKNOWN")
        elif result.returncode in (137,-9) and case["elapsed"]>=SECONDS:
            case.update(status="TIMEOUT")
        else:
            raise RuntimeError((case, result.stderr[-300:]))
        return case


def lane(index):
    k = KEYS[index]
    if sha(base.cnf(CASES[k]["gbd"])) != CASES[k]["sha256"]:
        raise ValueError(k)
    cases = []
    for mode in sorted(MODES,key=lambda m:sha256(f"{k}/{m}".encode()).digest()):
        cases.append(attempt(k,mode,32+index))
        base.save(Path(f"lane-{k}.json"),cases)
    return cases


if __name__=="__main__":
    base.capacity()
    with ThreadPoolExecutor(8) as pool:
        data = [x for part in pool.map(lane,range(len(KEYS))) for x in part]
    print(json.dumps(dict(binary=sha(EXE), budget=CONFLICTS, seconds=SECONDS, modes=MODES, cases=data),indent=2))
