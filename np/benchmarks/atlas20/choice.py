"""Paired live-probe diagnostic on hash-verified retired public inputs."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
import time

from .probes import CASES, base, sha
from .live import EXE, CONFLICTS

KEYS = ("166e1e5a", "37202173", "337ee3de", "7fe153ce",
        "6ddda968", "981b0e85", "ff706804", "18416a9a")
SECONDS = 55
MEMORY = 4_000_000_000
# Each active mode and its observer use the same physical affinity.
GROUPS = (("plain", "observe0", "root", "initial"), ("observe4", "depth4"),
          ("observe8", "depth8", "observe_screen", "screen"))
MODES = {"plain":["--plain"], "initial":["--first=0", "--depth=0", "--stop=1"],
         "root":["--depth=0"], "depth4":["--depth=4"], "depth8":["--depth=8"],
         "screen":["--depth=8","--screen"]}
for key, ctrl in [("root","observe0"), ("depth4","observe4"), ("depth8","observe8"),
                  ("screen","observe_screen")]:
    MODES[ctrl] = ["--observer", *MODES[key]]


def inputs():
    cases = CASES.copy()
    for f in ("atlas10/inputs0","atlas10/inputs1","atlas11/inputs0"):
        path = Path(__file__).parents[1]/(f+".json")
        cases.update({c["gbd"][:8]:c for c in json.loads(path.read_bytes())["instances"]})
    return {k:cases[k] for k in KEYS}


def parse(lines):
    probes, report = [], {}
    for line in lines:
        s = line.split()
        if s[:2] == ["c","probe"]:
            probes.append(dict(conflicts=int(s[2]), guard=list(map(int,s[4:-3])), live=int(s[-1])))
        elif s[:2] == ["c","scan"]:
            probes[-1].update(result=s[2], **dict(zip(s[3::2],map(int,s[4::2]),strict=True)))
        elif s[:2] == ["c","hook"]:
            probes[-1]["kind"] = s[2]
            probes[-1]["steps"] = int(s[s.index("steps")+1])
        elif s[:2] == ["c","cited"]:
            probes[-1].setdefault("cited",[]).append(list(map(int,s[8:-1])) + [int(s[2]),int(s[4]),int(s[6])])
        elif s[:2] == ["c","support"]:
            probes[-1]["support"] = dict(zip(s[2::2],map(int,s[3::2]),strict=True))
        elif s[:2] == ["c","screen"]:
            report["screen"] = dict(zip(s[2::2],map(int,s[3::2]),strict=True))
        elif s[:2] == ["c","attach"]:
            report.update(attached=int(s[2]),observed=int(s[4]))
        elif s[:2] == ["c","mode"]:
            report.update(zip(s[3::2],map(int,s[4::2]),strict=True))
    return dict(report, scans=probes)


def attempt(k, meta, mode, cpu, cap=None):
    src = base.cnf(meta["gbd"])
    if cap is None:
        cap = 2000000 if meta["m"] > 250000 else 250000
    with tempfile.TemporaryDirectory(dir=".") as name:
        dest = Path(name)/"proof"
        scope = ["systemd-run","--user","--scope","-q","-p",f"MemoryMax={MEMORY}",
                 "-p","MemorySwapMax=0","--","taskset","-c",str(cpu),"nice","-n","15"]
        cmd = [*scope,"timeout","-s","KILL",str(SECONDS),EXE,"--wide","--verbose",
               f"--stop={CONFLICTS}",f"--cap-us={cap}",*MODES[mode],src,dest]
        start = time.monotonic()
        result = subprocess.run(cmd, capture_output=True, timeout=SECONDS+30)
        lines = result.stdout.decode().splitlines()
        case = dict(key=k,mode=mode,cpu=cpu,elapsed=time.monotonic()-start,cap_us=cap,
                    code=result.returncode, bytes=dest.stat().st_size if dest.exists() else 0,
                    **parse(lines))
        if result.returncode==20 and "s UNSATISFIABLE" in lines:
            start = time.monotonic()
            check = subprocess.run([*scope,"timeout","-s","KILL","120",base.checker(True),src,dest],
                                   capture_output=True,timeout=140)
            if check.returncode or b"c VERIFIED" not in check.stdout.splitlines():
                raise RuntimeError((k,mode,check.stdout[-200:],check.stderr[-200:]))
            case.update(status="VERIFIED",check_s=time.monotonic()-start,sha256=sha(dest))
        elif result.returncode==0 and "s UNKNOWN" in lines:
            case.update(status="UNKNOWN")
        elif result.returncode in (137,-9) and case["elapsed"]>=SECONDS:
            case.update(status="TIMEOUT")
        else:
            raise RuntimeError((k,mode,case["code"],result.stderr[-300:]))
        return case


def lane(job):
    i, j, meta = job
    k = KEYS[i]
    cases = []
    for mode in sorted(GROUPS[j],key=lambda m:sha256(f"{k}/{m}".encode()).digest()):
        row = attempt(k,meta,mode,64+3*i+j)
        print(k,mode,row["status"],round(row["elapsed"],2),row.get("hits"),flush=True)
        cases.append(row)
        base.save(Path(f"choice-{k}-{j}.json"),cases)
    return cases


if __name__=="__main__":
    base.capacity()
    meta = inputs()
    for k,c in meta.items():
        if sha(base.cnf(c["gbd"]))!=c["sha256"]:
            raise ValueError(k)
    lanes = [(i,j,meta[k]) for i,k in enumerate(KEYS) for j in range(len(GROUPS))]
    machine = int(Path("/proc/meminfo").read_text().split("MemTotal:")[1].split()[0])*1024
    if 2*(len(lanes)*MEMORY+2_000_000_000)>machine:
        raise RuntimeError("aggregate cap exceeds half host")
    with ThreadPoolExecutor(len(lanes)) as pool:
        data = [x for part in pool.map(lane,lanes) for x in part]
    base.save(Path("choice.json"),dict(binary=sha(EXE), checker=sha(base.checker(True)), inputs=meta,
              budget=CONFLICTS, seconds=SECONDS, memory=MEMORY, modes=MODES, cases=data))
