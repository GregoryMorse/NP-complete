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
from np.benchmarks.blind25.build import binary

HERE=Path(__file__).parent
PLAN=Path("freeze.json")
LOCK=Path("inputs.json")
OUT=Path("measurements.json")
CASES=json.loads((HERE/"selection.json").read_bytes())["instances"]
FRONT={"20":Path("old/bin/atlas-front"),"25":route.FRONT}
ARMS={(f"{v}-{b}" if v else b):(v,b,"binary-drop")
      for v in ("","20","25") for b in ("cadical","kissat","ae")}
MEMORY=4_000_000_000
SOLVE,CHECK=60,180


def identity():
    files={**FRONT,"solver":route.BINARIES["cadical"],"kissat":route.BINARIES["kissat"],
           "ae":binary("ae"),"lrat":route.checker(True),"drat":route.checker(False),
           "decode":proof_io.DECODER}
    def read(rel):
        return json.loads((HERE.parent/rel).read_bytes())
    pins=read("atlas20/panel/freeze.json")["binaries"]
    pins.update({"ae":read("atlas13/long_freeze.json")["binaries"]["ae-solver"],
                 "25":read("atlas25/results.json")["front"]})
    hashes={name:sha(path) for name,path in files.items()}
    for name,value in hashes.items():
        if pins[name]!=value:
            raise RuntimeError(f"binary changed: {name}")
    sources=[HERE/name for name in ("run.py","select_cases.py","build.sh")]
    sources.extend(Path(m.__file__) for m in (base,route,proof_io))
    sources.extend(Path("np")/path for path in ("native_sat/bench.py","competitive_sat.py",
                                               "benchmarks/atlas08/panel.py"))
    return dict(binaries=hashes, sources={p.relative_to(Path.cwd()).as_posix():sha(p)
                                         for p in (src.resolve() for src in sources)},
                control="69d9875ee92dead816db8011ecfb340dc93a3b6f",
                release="c6d5abd8868cfb6cc7520cd8ba356852abc2e6c6",
                selection=sha(HERE/"selection.json"),front_ms=1000,transport_ms=3000,
                seconds=SOLVE,check_s=CHECK,bytes=MEMORY,seed=0,advice_bytes=proof_io.BLOCK,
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
    if variant:
        route.BINARIES["front"]=FRONT[variant]
    # Keep stage timings even if a later backend/checker exhausts its budget.
    original=route.attempt
    stages=[]
    def record(engine,*args,**kwargs):
        from time import perf_counter
        start=perf_counter()
        status,end,stats=original(engine,*args,**kwargs)
        stages.append(dict(engine=engine,status=status,seconds=end-start,stats=stats))
        return status,end,stats
    route.attempt=record
    with tempfile.TemporaryDirectory(dir=".") as name:
        try:
            r=route.solve(cnf(case["gbd"]),Path(name)/"case",backend=backend,seed=0,
                          proof_mode=mode,front_ms=1000 if variant else 0,
                          planning_ms=3000 if variant=="25" else 0,seconds=SOLVE,check_seconds=CHECK)
        except subprocess.TimeoutExpired:
            r=dict(status="CHECK_TIMEOUT")
        except (RuntimeError,ValueError,subprocess.CalledProcessError) as e:
            r=dict(status="ERROR",reason=str(e)[:320])
        r.setdefault("stages",stages)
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
             sys.executable,"-B","-m","np.benchmarks.atlas26.run","worker",str(i),arm,str(cpu)]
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
            if len(CASES)!=32 or (MEMORY*len(CASES)+2_000_000_000)*2>total:
                raise RuntimeError("aggregate cap exceeds half host")
            with ThreadPoolExecutor(len(CASES)) as pool:
                data=[x for part in pool.map(lane,range(len(CASES))) for x in part]
            base.save(OUT,dict(lock=sha(LOCK),trials=data))
        else:
            raise ValueError(action)
