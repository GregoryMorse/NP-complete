"""Linux paired experiment. The freeze action never opens an input."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile

from np.benchmarks.atlas08 import run as base
from np.benchmarks.atlas08.panel import cnf, get
from np.native_sat import route, proof_io
from np.native_sat.build import sha

HERE=Path(__file__).parent
PLAN=Path("freeze.json")
LOCK=Path("inputs.json")
OUT=Path("measurements.json")
CASES=json.loads((HERE/"selection.json").read_bytes())["instances"]
FRONT={"13":Path("old/bin/atlas-front"),"156":Path("rr156/atlas-front"),"20":route.FRONT}
ARMS={"13":("13","cadical","binary-drop"),
      "156":("156","cadical","binary-drop"),
      "20":("20","cadical","binary-drop"),
      "20-binary":("20","cadical","binary"),
      "20-text":("20","cadical","text"),
      "20-kissat":("20","kissat","binary-drop")}
MEMORY=6_000_000_000
SOLVE,CHECK=60,180


def identity():
    files={**FRONT,"solver":route.BINARIES["cadical"],"kissat":route.BINARIES["kissat"],
           "lrat":route.checker(True),"drat":route.checker(False),"decode":proof_io.DECODER}
    pins=json.loads((HERE.parents[1]/"atlas13"/"long_freeze.json").read_bytes())["binaries"]
    hashes={name:sha(path) for name,path in files.items()}
    for name in ("13","solver","kissat","lrat","drat"):
        if hashes[name]!=pins[files[name].name]:
            raise RuntimeError("baseline changed")
    if hashes["156"]!=json.loads((HERE.parent/"transferplan.json").read_bytes())["binaries"]["atlas20"]:
        raise RuntimeError("RR156 baseline changed")
    sources=[HERE/"run.py",HERE/"select_cases.py",Path(route.__file__),Path(proof_io.__file__)]
    return dict(binaries=hashes, sources={p.name:sha(p) for p in sources},
                selection=sha(HERE/"selection.json"),front_ms=1000,seconds=SOLVE,check_s=CHECK,
                bytes=MEMORY,seed=0,advice_bytes=proof_io.BLOCK,
                arms={k:list(v) for k,v in ARMS.items()})


def worker(index,arm,cpu):
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    os.sched_setaffinity(0,{cpu})
    group=Path("/sys/fs/cgroup")/Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    def stat(k):
        return int((group/("memory."+k)).read_text())
    if not 0<=MEMORY-stat("max")<os.sysconf("SC_PAGE_SIZE") or stat("swap.max"):
        raise RuntimeError("invalid scope")
    case=CASES[index]
    variant,backend,mode=ARMS[arm]
    route.BINARIES["front"]=FRONT[variant]
    with tempfile.TemporaryDirectory(dir=".") as name:
        try:
            r=route.solve(cnf(case["gbd"]),Path(name)/"case",backend=backend,seed=0,
                          proof_mode=mode,front_ms=1000,seconds=SOLVE,check_seconds=CHECK)
        except subprocess.TimeoutExpired:
            r=dict(status="CHECK_TIMEOUT")
        except (RuntimeError,ValueError,subprocess.CalledProcessError) as e:
            r=dict(status="ERROR",reason=str(e)[:320])
        if int(dict(x.split() for x in (group/"memory.events").read_text().splitlines())["oom_kill"]):
            r.update(status="OOM")
        if r["status"] in ("SAT","UNSAT") and r["status"].lower()!=case["result"]:
            raise ValueError("answer mismatch")
        if r["status"] in ("SAT","UNSAT") and not r.get("certificate"):
            raise ValueError("missing verification")
        return dict(r,cpu=cpu,peak=stat("peak"),index=index,arm=arm,gbd=case["gbd"])


def lane(i):
    g=CASES[i]["gbd"]
    cpu=32+i
    rows=[]
    for arm in sorted(ARMS,key=lambda a:sha256((g+"/"+a).encode()).digest()):
        path=Path(f"panel-{i}-{arm}.json")
        if path.exists():
            raise FileExistsError(path)
        cmd=["systemd-run","--user","--scope","-q","-p",f"MemoryMax={MEMORY}",
             "-p","MemorySwapMax=0","-p","OOMPolicy=continue","--","nice","-n","15",
             sys.executable,"-B","-m","np.benchmarks.atlas20.panel.run","worker",str(i),arm,str(cpu)]
        row=json.loads(subprocess.check_output(cmd,timeout=SOLVE+CHECK+90))
        base.save(path,row)
        print(i,arm,row["status"],flush=True)
        rows.append(row)
    return rows


if __name__=="__main__":
    action=sys.argv[1]
    if action=="worker":
        print(json.dumps(worker(int(sys.argv[2]),sys.argv[3],int(sys.argv[4]))))
    elif action=="freeze":
        if PLAN.exists() or any(cnf(c["gbd"]).exists() for c in CASES):
            raise RuntimeError("need a fresh panel")
        base.save(PLAN,identity())
    else:
        if identity()!=json.loads(PLAN.read_bytes()):
            raise RuntimeError("freeze changed")
        if action=="fetch":
            if LOCK.exists():
                raise FileExistsError(LOCK)
            with ThreadPoolExecutor(3) as pool:
                rows=list(pool.map(get,CASES))
            base.save(LOCK,dict(plan=sha(PLAN),instances=rows))
        elif action=="run":
            lock=json.loads(LOCK.read_bytes())
            if lock["plan"]!=sha(PLAN):
                raise ValueError("input lock changed")
            for c,r in zip(CASES,lock["instances"],strict=True):
                if any(c[k]!=r[k] for k in c) or sha(cnf(c["gbd"]))!=r["sha256"]:
                    raise ValueError("input changed")
            base.capacity()
            total=int(Path("/proc/meminfo").read_text().split("MemTotal:")[1].split()[0])*1024
            if (MEMORY*len(CASES)+2_000_000_000)*2>total:
                raise RuntimeError("aggregate cap exceeds half host")
            with ThreadPoolExecutor(len(CASES)) as pool:
                data=[x for part in pool.map(lane,range(len(CASES))) for x in part]
            base.save(OUT,dict(lock=sha(LOCK),trials=data))
        else:
            raise ValueError(action)
