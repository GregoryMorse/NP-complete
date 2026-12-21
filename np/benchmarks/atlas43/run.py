"""Atlas 3.5.1 with the new proof window. One physical core per matched block."""
import shutil
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
import time
from pathlib import Path
import resource
import subprocess
import sys
import tempfile

from np.benchmarks.atlas08 import run as base
from np.benchmarks.atlas08.panel import cnf, get
from np.native_sat import route, proof_io
from np.native_sat.build import sha
from np.native_sat.bench import checker
from np.benchmarks.blind25.build import binary

HERE=Path(__file__).parent
PLAN=Path("freeze.json")
LOCK=Path("inputs.json")
OUT=Path("measurements.json")
CASES=json.loads((HERE/"selection.json").read_bytes())["instances"]
ARMS=("cadical","kissat","ae")
MEMORY=4_000_000_000
SOLVE,CHECK=60,180
LANES=30


def identity():
    files={"front":route.FRONT,"solver":route.BINARIES["cadical"],"kissat":route.BINARIES["kissat"],
           "ae":binary("ae"),"lrat":checker(True),"drat":checker(False),"decode":proof_io.DECODER}
    pins=json.loads((HERE.parent/"atlas33/freeze.json").read_bytes())["binaries"]
    pins["front"]="6c7432ce2bfd3ed75765ca4af33d6d6309e207165ecd69bfcb2f4d99380f2766"
    hashes={name:sha(path) for name,path in files.items()}
    for name,value in hashes.items():
        if pins[name]!=value:
            raise RuntimeError(f"binary changed: {name}")
    sources=[HERE/"run.py",HERE/"select_cases.py",HERE.parent/"blind25/build.py"]
    sources.extend(Path(m.__file__) for m in (base,route,proof_io))
    sources.extend(Path("np")/path for path in ("native_sat/bench.py","competitive_sat.py",
                                               "benchmarks/atlas08/panel.py"))
    return dict(binaries=hashes, sources={p.relative_to(Path.cwd()).as_posix():sha(p)
                                         for p in (src.resolve() for src in sources)},
                selection=sha(HERE/"selection.json"),front_ms=100,proof_ms=route.PROOF_MS,
                seconds=SOLVE,check_s=CHECK,bytes=MEMORY,seed=0,advice_bytes=proof_io.BLOCK,
                shards=[list(range(60)),list(range(60,120))],lanes=LANES,arms=list(ARMS))


def worker(index,arm,cpu):
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    os.sched_setaffinity(0,{cpu})
    group=Path("/sys/fs/cgroup")/Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    def stat(k):
        return int((group/("memory."+k)).read_text())
    if not 0<=MEMORY-stat("max")<os.sysconf("SC_PAGE_SIZE") or stat("swap.max"):
        raise RuntimeError("invalid scope")
    case=CASES[index]
    api=route
    # Keep stage timings even if a later backend/checker exhausts its budget.
    original=api.attempt
    stages=[]
    def record(engine,*args,**kwargs):
        from time import perf_counter
        start=perf_counter()
        status,end,stats=original(engine,*args,**kwargs)
        stages.append(dict(engine=engine,status=status,seconds=end-start,stats=stats))
        return status,end,stats
    api.attempt=record
    with tempfile.TemporaryDirectory(dir=".") as name:
        try:
            began=time.perf_counter()
            r=api.solve(cnf(case["gbd"]),Path(name)/"case",backend=arm,seed=0,
                        proof_mode="binary-drop",seconds=SOLVE,check_seconds=CHECK)
        except subprocess.TimeoutExpired:
            r=dict(status="CHECK_TIMEOUT")
        except (RuntimeError,ValueError,subprocess.CalledProcessError) as e:
            r=dict(status="ERROR",reason=str(e)[:320])
        r["wall"]=time.perf_counter()-began
        r.setdefault("stages",stages)
        if int(dict(x.split() for x in (group/"memory.events").read_text().splitlines())["oom_kill"]):
            r.update(status="CHECK_OOM" if stages and stages[-1]["status"] in ("SAT","UNSAT") else "OOM")
        if (r["status"] in ("SAT","UNSAT") and case["result"]!="unknown"
                and r["status"].lower()!=case["result"]):
            raise ValueError("answer mismatch")
        if r["status"] in ("SAT","UNSAT") and not r.get("certificate"):
            raise ValueError("missing verification")
        return dict(r,cpu=cpu,peak=stat("peak"),index=index,arm=arm,gbd=case["gbd"])


def block(i):
    g=CASES[i]["gbd"]
    cpu=32+i%LANES
    rows=[]
    for arm in sorted(ARMS,key=lambda a:sha256((g+"/"+a).encode()).digest()):
        path=Path(f"panel-{i}-{arm}.json")
        if path.exists():
            saved=json.loads(path.read_bytes())
            if (saved["gbd"],saved["index"],saved["arm"],saved["cpu"])!=(g,i,arm,cpu):
                raise ValueError("trial receipt mismatch")
            rows.append(saved)
            continue
        cmd=["systemd-run","--user","--scope","-q","-p",f"MemoryMax={MEMORY}",
             "-p","MemorySwapMax=0","-p","OOMPolicy=continue","--","nice","-n","15",
             sys.executable,"-B","-m","np.benchmarks.atlas43.run","worker",str(i),arm,str(cpu)]
        row=json.loads(subprocess.check_output(cmd,timeout=SOLVE+CHECK+90))
        base.save(path,row)
        print("completed",i,arm,flush=True)
        rows.append(row)
    return rows


if __name__=="__main__":
    action=sys.argv[1]
    if action=="worker":
        print(json.dumps(worker(int(sys.argv[2]),sys.argv[3],int(sys.argv[4]))))
    elif action=="freeze":
        if len(CASES)!=120 or PLAN.exists() or any(cnf(c["gbd"]).exists() for c in CASES):
            raise RuntimeError("need a fresh panel")
        base.save(PLAN,identity())
    else:
        if identity()!=json.loads(PLAN.read_bytes()):
            raise RuntimeError("freeze changed")
        shard=int(sys.argv[2])
        indices=json.loads(PLAN.read_bytes())["shards"][shard]
        cases=[CASES[i] for i in indices]
        if action=="fetch":
            if LOCK.exists():
                raise FileExistsError(LOCK)
            with ThreadPoolExecutor(3) as pool:
                rows=list(pool.map(get,cases))
            seen=set()
            for r in rows:
                if r["sha256"] in seen:
                    raise ValueError("duplicate content")
                seen.add(r["sha256"])
            base.save(LOCK,dict(plan=sha(PLAN),shard=shard,instances=rows))
        elif action=="run":
            lock=json.loads(LOCK.read_bytes())
            if lock["plan"]!=sha(PLAN) or lock["shard"]!=shard or OUT.exists():
                raise ValueError("wrong lock or completed shard")
            for c,r in zip(cases,lock["instances"],strict=True):
                if any(c[k]!=r[k] for k in c) or sha(cnf(c["gbd"]))!=r["sha256"]:
                    raise ValueError("input changed")
            base.capacity()
            if os.getloadavg()[0]>16:
                raise RuntimeError("defer while busy")
            total=int(Path("/proc/meminfo").read_text().split("MemTotal:")[1].split()[0])*1024
            if (MEMORY*LANES+2_000_000_000)*2>total:
                raise RuntimeError("aggregate cap exceeds half host")
            if len({(Path(f"/sys/devices/system/cpu/cpu{32+i%32}/topology/thread_siblings_list").read_text()) for i in range(LANES)})!=LANES:
                raise RuntimeError("SMT overlap")
            started=time.time()
            def lane(j):
                rows=[]
                for i in indices[j::LANES]:
                    if shutil.disk_usage(".").free<60_000_000_000:
                        raise RuntimeError("low scratch space")
                    rows.extend(block(i))
                return rows
            with ThreadPoolExecutor(LANES) as pool:
                data=[x for part in pool.map(lane,range(LANES)) for x in part]
            base.save(OUT,dict(lock=sha(LOCK),shard=shard,elapsed=time.time()-started,trials=data))
        else:
            raise ValueError(action)
