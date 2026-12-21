"""Frozen Atlas 3.1 vs 3.0. Each formula stays on one physical CPU across arms."""
import importlib.util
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
FRONT={"30":Path("old/bin/atlas-front"),"31":route.FRONT}
PRIOR=Path("old/np/native_sat/route.py")
RELEASE="ac85fc1d7d36254391cc30fd29a7906964d5a8fe"
CONTROL="20252994f61678f5c6348e830b6d497e47d0b93f"
ARMS={(f"{v}-{b}" if v else b):(v,b,"binary-drop")
      for v in ("","30","31") for b in ("cadical","kissat","ae")}
MEMORY=4_000_000_000
SOLVE,CHECK=60,180


def identity():
    files={**FRONT,"solver":route.BINARIES["cadical"],"kissat":route.BINARIES["kissat"],
           "ae":binary("ae"),"lrat":checker(True),"drat":checker(False),
           "decode":proof_io.DECODER}
    def read(rel):
        return json.loads((HERE.parent/rel).read_bytes())
    pins=read("atlas33/freeze.json")["binaries"]
    del pins["27"]
    pins["31"]="f086775ebefe748f6ab96265b2e261be6317141a0ba14f47952cfbff6410971e"
    hashes={name:sha(path) for name,path in files.items()}
    for name,value in hashes.items():
        if pins[name]!=value:
            raise RuntimeError(f"binary changed: {name}")
    sources=[PRIOR,HERE/"run.py",HERE/"select_cases.py",HERE/"replay.py",HERE.parent/"atlas33/strict.py"]
    sources.extend([HERE.parent/"atlas26/build.sh",HERE.parent/"blind25/build.py"])
    sources.extend(Path(m.__file__) for m in (base,route,proof_io))
    sources.extend(Path("np")/path for path in ("native_sat/bench.py","competitive_sat.py",
                                               "benchmarks/atlas08/panel.py"))
    return dict(binaries=hashes, sources={p.relative_to(Path.cwd()).as_posix():sha(p)
                                         for p in (src.resolve() for src in sources)},
                control=CONTROL,release=RELEASE,selection=sha(HERE/"selection.json"),
                front_ms=100,transport_ms=3000,binary_ms=600,support_ms=6000,
                seconds=SOLVE,check_s=CHECK,bytes=MEMORY,seed=0,advice_bytes=proof_io.BLOCK,
                shards=[list(range(32)),list(range(32,len(CASES)))],
                prior_hashes=sha(HERE/"retired.json"),
                primary="Broad verified solves, then summed PAR-2. 31-cadical vs 30-cadical and cadical.",
                secondary="All backends separately. Focus panel never pooled with broad scores.",
                windows="False if granted without a checked frontend answer, even if CDCL solves. "
                        "Report per trial, per input and per grant. Extra 31-off run has neither extension.",
                arms={k:list(v) for k,v in ARMS.items()})


def controller(variant):
    if variant!="30":
        return route
    spec=importlib.util.spec_from_file_location("np.native_sat.route30",PRIOR)
    old=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(old)
    return old


def worker(index,arm,cpu):
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    os.sched_setaffinity(0,{cpu})
    group=Path("/sys/fs/cgroup")/Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    def stat(k):
        return int((group/("memory."+k)).read_text())
    if not 0<=MEMORY-stat("max")<os.sysconf("SC_PAGE_SIZE") or stat("swap.max"):
        raise RuntimeError("invalid scope")
    case=CASES[index]
    off=arm=="31-off"
    variant,backend,mode=("31","none","binary-drop") if off else ARMS[arm]
    api=controller(variant)
    if variant:
        api.BINARIES["front"]=FRONT[variant]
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
            r=api.solve(cnf(case["gbd"]),Path(name)/"case",backend=backend,seed=0,
                          proof_mode=mode,front_ms=100 if variant else 0,
                          planning_ms=3000 if variant else 0,seconds=SOLVE,check_seconds=CHECK,
                          **(dict(binary_ms=0,support_ms=0) if off else {}))
        except subprocess.TimeoutExpired:
            r=dict(status="CHECK_TIMEOUT")
        except (RuntimeError,ValueError,subprocess.CalledProcessError) as e:
            r=dict(status="ERROR",reason=str(e)[:320])
        r.setdefault("stages",stages)
        if int(dict(x.split() for x in (group/"memory.events").read_text().splitlines())["oom_kill"]):
            r.update(status="OOM")
        if (r["status"] in ("SAT","UNSAT") and case["result"]!="unknown"
                and r["status"].lower()!=case["result"]):
            raise ValueError("answer mismatch")
        if r["status"] in ("SAT","UNSAT") and not r.get("certificate"):
            raise ValueError("missing verification")
        return dict(r,cpu=cpu,peak=stat("peak"),index=index,arm=arm,gbd=case["gbd"])


def lane(i):
    g=CASES[i]["gbd"]
    cpu=32+i%32
    rows=[]
    for arm in sorted([*ARMS,"31-off"],key=lambda a:sha256((g+"/"+a).encode()).digest()):
        path=Path(f"panel-{i}-{arm}.json")
        if path.exists():
            saved=json.loads(path.read_bytes())
            if (saved["gbd"],saved["index"],saved["arm"],saved["cpu"])!=(g,i,arm,cpu):
                raise ValueError("trial receipt mismatch")
            rows.append(saved)
            continue
        cmd=["systemd-run","--user","--scope","-q","-p",f"MemoryMax={MEMORY}",
             "-p","MemorySwapMax=0","-p","OOMPolicy=continue","--","nice","-n","15",
             sys.executable,"-B","-m","np.benchmarks.atlas35.run","worker",str(i),arm,str(cpu)]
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
        if len(CASES)!=61 or PLAN.exists() or any(cnf(c["gbd"]).exists() for c in CASES):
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
            seen=set(json.loads((HERE/"retired.json").read_bytes()))
            for r in rows:
                if r["sha256"] in seen:
                    raise ValueError("retired or duplicate content")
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
            if (MEMORY*len(cases)+2_000_000_000)*2>total:
                raise RuntimeError("aggregate cap exceeds half host")
            if len({(Path(f"/sys/devices/system/cpu/cpu{32+i%32}/topology/thread_siblings_list").read_text()) for i in indices})!=len(indices):
                raise RuntimeError("SMT overlap")
            started=time.time()
            with ThreadPoolExecutor(len(cases)) as pool:
                data=[x for part in pool.map(lane,indices) for x in part]
            base.save(OUT,dict(lock=sha(LOCK),shard=shard,elapsed=time.time()-started,trials=data))
        else:
            raise ValueError(action)
