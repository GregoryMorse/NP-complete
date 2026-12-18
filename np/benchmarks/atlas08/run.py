"""Frozen Main 2026 experiment. Assign complete input blocks to a single host."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
from queue import Queue
from random import Random
import shutil
import subprocess
import sys
import tempfile
import time

from np.benchmarks.blind25.build import binary
from np.benchmarks.blind25.data import WORK, cnf
from np.native_sat import route
from np.native_sat.bench import checker
from np.native_sat.build import sha
from np.native_sat.rewrite import run as rewrite
from .panel import HERE, cases

ENGINES = ("atlas", "cadical", "kissat", "ae")
SEED = 801726
CAP = 12_000_000_000
TIME = 60
CHECK = 300
WORKERS = 10
FREEZE = HERE/"freeze.json"
ROOT = HERE.parents[2]


def identity():
    files = [HERE/name for name in ("selection.json","panel.py","run.py")]
    files += [ROOT/"np"/name for name in (
        "competitive_sat.py", "benchmarks/blind25/build.py", "benchmarks/blind25/data.py",
        "benchmarks/atlas04/panel.py", "native_sat/bench.py", "native_sat/build.py",
        "native_sat/public.py", "native_sat/route.py", "native_sat/rewrite/run.py",
        "native_sat/rewrite/build.py", "optimality/memory.py")]
    native = ROOT/"np/native_sat"
    for folder in (native,native/"rewrite"):
        for ext in ("*.cpp","*.hpp"):
            files.extend(sorted(folder.glob(ext)))
    tools = [*route.BINARIES.values(), binary("ae"), checker(True), checker(False), rewrite.BINARY]
    return dict(sources={p.relative_to(ROOT).as_posix():sha(p) for p in files},
                binaries={p.name:sha(p) for p in tools}, order_seed=SEED, solver_seed=0,
                cap_bytes=CAP, seconds=TIME, check_seconds=CHECK, engines=list(ENGINES),
                workers=WORKERS, policy="auto with CaDiCaL fallback, stock references, one attempt")


def frozen():
    if identity() != json.loads(FREEZE.read_bytes()):
        raise RuntimeError("config changed since freeze")


def schedule(shard):
    orders = {}
    for case in cases(shard):
        orders[case["gbd"]] = Random(SEED+int(case["gbd"],16)).sample(ENGINES,4)
    return [(g, order[i]) for i in range(4) for g,order in orders.items()]


def job(engine, gbd, expected, cpu):
    import resource
    resource.setrlimit(resource.RLIMIT_CORE, (0,0))
    os.sched_setaffinity(0,{cpu})
    group = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    def stat(key):
        return int((group/("memory."+key)).read_text())
    if not 0 <= CAP-stat("max") < os.sysconf("SC_PAGE_SIZE") or stat("swap.max"):
        raise RuntimeError("uncapped job")
    src = cnf(gbd)
    if sha(src)!=expected:
        raise ValueError("input changed")
    # AE and Kissat share the same command line and DRAT checker. Only this
    # one trial's private process sees the replacement executable.
    if engine=="ae":
        route.BINARIES["kissat"] = binary("ae")
    mode = "auto" if engine=="atlas" else "stock"
    backend = "cadical" if engine in ("cadical","atlas") else "kissat"
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        start = time.perf_counter()
        try:
            row = rewrite.solve(src,Path(tmp)/"trial",mode,backend,seconds=TIME,seed=0,check_seconds=CHECK)
        except (OSError,ValueError,RuntimeError,MemoryError,subprocess.SubprocessError) as err:
            row = dict(status="ERROR", detail=str(err)[-600:], seconds=time.perf_counter()-start)
        events = dict(line.split() for line in (group/"memory.events").read_text().splitlines())
        row.update(peak=stat("peak"), oom=int(events["oom_kill"]),
                   max_rss_bytes=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss*1024)
        if row["oom"]:
            row["status"]="OOM"
        elif row.get("check_s",0)>CHECK:
            row["status"]="CHECK_TIMEOUT"
        good = row["status"] in ("SAT","UNSAT")
        if good and (row["seconds"]>TIME or "sha256" not in row):
            raise RuntimeError("uncertified score")
        row["par2"] = row["seconds"] if good else 2*TIME
        return row


def cores():
    physical = {}
    for cpu in sorted(os.sched_getaffinity(0)):
        sib = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text()
        physical.setdefault(sib,cpu)
    return list(physical.values())[-WORKERS:]


def capacity():
    for _ in range(120):
        mem = {l.split(":")[0]:int(l.split()[1])*1024 for l in Path("/proc/meminfo").read_text().splitlines()
               if l.startswith(("MemTotal:","MemAvailable:"))}
        if (WORKERS*CAP+2_000_000_000)*2 > mem["MemTotal"]:
            raise RuntimeError("more than half of memory")
        if (mem["MemAvailable"]>mem["MemTotal"]*0.56 and os.getloadavg()[0]<WORKERS+12
                and shutil.disk_usage(WORK).free>50_000_000_000):
            return
        time.sleep(20)
    raise RuntimeError("busy server")


def save(path,data):
    tmp=path.with_suffix(".pending")
    tmp.write_text(json.dumps(data,indent=2)+"\n")
    tmp.replace(path)


def launch(shard):
    import fcntl
    frozen()
    guard=(WORK/"active08.lock").open("a+b")
    fcntl.flock(guard,fcntl.LOCK_EX | fcntl.LOCK_NB)
    path=WORK/f"inputs{shard}.json"
    manifest=json.loads(path.read_bytes())
    inputs={r["gbd"]:r for r in manifest["instances"]}
    if (manifest["selection"]!=sha(HERE/"selection.json") or
        list(inputs)!=[r["gbd"] for r in cases(shard)]):
        raise ValueError("manifest mismatch")
    cpus=cores()
    if len(cpus)!=WORKERS:
        raise RuntimeError("too few physical cores")
    root=WORK/f"panel08-{shard}"
    root.mkdir(exist_ok=True)
    name=next(l.split(":",1)[1].strip() for l in Path("/proc/cpuinfo").read_text().splitlines()
              if l.startswith("model name"))
    meta=dict(shard=shard,freeze=sha(FREEZE),inputs=sha(path),cpus=cpus,model=name,
              linux=platform.release(),python=platform.python_version())
    if (root/"meta.json").exists() and json.loads((root/"meta.json").read_bytes())!=meta:
        raise RuntimeError("resumption environment changed")
    save(root/"meta.json",meta)
    queue=Queue()
    for task in schedule(shard):
        queue.put(task)
    def now():
        return datetime.now(timezone.utc).isoformat()
    def lane(cpu):
        from queue import Empty
        while True:
            try:
                gbd,engine=queue.get_nowait()
            except Empty:
                return
            target=root/f"{gbd}-{engine}.json"
            if target.exists():
                continue
            capacity()
            cmd=["systemd-run","--user","--scope","-q","-p",f"MemoryMax={CAP}",
                 "-p","MemorySwapMax=0","-p","OOMPolicy=continue","--","nice","-n","15",
                 sys.executable,"-B","-m","np.benchmarks.atlas08.run","worker",engine,gbd,
                 inputs[gbd]["sha256"],str(cpu)]
            start=now()
            p=subprocess.run(cmd,capture_output=True,text=True,timeout=TIME+CHECK+180)
            if p.returncode:
                raise RuntimeError(p.stderr[-700:])
            row=json.loads(p.stdout)
            if row["status"] in ("SAT","UNSAT") and row["status"].lower()!=inputs[gbd]["result"]:
                raise RuntimeError("verified result conflicts with reference")
            row.update(gbd=gbd,engine=engine,cpu=cpu,family=inputs[gbd]["family"],start=start,end=now())
            save(target,row)
            print(gbd,engine,row["status"],round(row["seconds"],4),flush=True)
    with ThreadPoolExecutor(WORKERS) as pool:
        list(pool.map(lane,cpus))
    rows=[json.loads((root/f"{g}-{e}.json").read_bytes()) for g,e in schedule(shard)]
    save(WORK/f"results{shard}.json",dict(environment=meta,records=rows))
    print(Counter(r["status"] for r in rows))


if __name__=="__main__":
    if sys.argv[1]=="freeze":
        with FREEZE.open("x") as f:
            print(json.dumps(identity(),indent=2),file=f)
    elif sys.argv[1]=="worker":
        print(json.dumps(job(*sys.argv[2:5],int(sys.argv[5]))))
    elif sys.argv[1]=="start":
        launch(int(sys.argv[2]))
