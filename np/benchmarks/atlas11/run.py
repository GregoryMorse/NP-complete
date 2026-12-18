"""Predeclared six-way evaluation. Keep complete per-input comparisons on one host."""
from concurrent.futures import ThreadPoolExecutor
import importlib.util
from datetime import datetime, timezone
import json
from pathlib import Path
from queue import Queue, Empty
from random import Random
import subprocess
import sys
from unittest.mock import patch

from np.benchmarks.atlas08 import run as base

from .panel import cases

CONFIGS={"cadical":("stock","cadical"), "kissat":("stock","kissat"), "ae":("stock","kissat"),
         "atlas":("auto","cadical"), "previous":("auto","cadical"),
         "atlas-ae":("auto","kissat")}
SEED=1101726
HERE = Path(__file__).resolve().parent


PREVIOUS=base.ROOT/"np/tmp/atlas10"


def identity():
    d=base.identity()
    for path in [Path(__file__),HERE/"selection.json",HERE/"panel.py",
                 base.ROOT/"np/native_sat/rewrite/factor.py"]:
        d["sources"][path.resolve().relative_to(base.ROOT).as_posix()]=base.sha(path)
    original=HERE.parent/"atlas10"/"freeze.json"
    old=json.loads(original.read_bytes())
    for name in ("atlas-front","atlas-rewrite"):
        if base.sha(PREVIOUS/name)!=old["binaries"][name]:
            raise RuntimeError("1.0 binary mismatch")
    if base.sha(PREVIOUS/"run.py")!=old["sources"]["np/native_sat/rewrite/run.py"]:
        raise RuntimeError("1.0 controller mismatch")
    for path in (original,original.parent/"panel.py",original.parent/"selection.json"):
        d["sources"][path.relative_to(base.ROOT).as_posix()]=base.sha(path)
    d["previous"]={name:base.sha(PREVIOUS/name) for name in ("atlas-front","atlas-rewrite","run.py")}
    d.update(order_seed=SEED,engines=list(CONFIGS),
             policy="Six matched arms. Auto uses plain CaDiCaL LRAT on all successful rewrites.",
             variants={k:list(v) for k,v in CONFIGS.items()})
    return d


def frozen():
    if identity()!=json.loads((HERE/"freeze.json").read_bytes()):
        raise RuntimeError("configuration changed since freeze")


def order(rows):
    orders = [(r, Random(SEED+int(r["gbd"],16)).sample(list(CONFIGS),len(CONFIGS))) for r in rows]
    return [(r,o[i]) for i in range(len(CONFIGS)) for r,o in orders]


def worker(engine,gbd,digest,cpu):
    # Keep the frozen cgroup checks, timers, certificate checks and scoring.
    # Each worker runs once. Only its mode and fallback are overridden.
    mode,backend = CONFIGS[engine]
    if engine=="previous":
        spec=importlib.util.spec_from_file_location("np.native_sat.rewrite.frozen10",PREVIOUS/"run.py")
        controller=importlib.util.module_from_spec(spec)
        spec.loader.exec_module(controller)
        controller.BINARY=PREVIOUS/"atlas-rewrite"
        base.route.BINARIES["front"]=PREVIOUS/"atlas-front"
        original=controller.solve
    else:
        original=base.rewrite.solve
    def configured(src,dest,old_mode,old_backend,**kw):
        return original(src,dest,mode,backend,**kw)
    with patch.object(base.rewrite,"solve",configured):
        # The existing AE adapter substitutes the executable behind the
        # Kissat command line. Successful rewrites still call CaDiCaL.
        return base.job("ae" if engine in ("ae","atlas-ae") else "cadical",gbd,digest,cpu)


def launch(i):
    import fcntl
    frozen()
    stamp=HERE/"freeze.json"
    guard = (base.WORK/"active11.lock").open("a+b")
    fcntl.flock(guard,fcntl.LOCK_EX | fcntl.LOCK_NB)
    path = HERE/f"inputs{i}.json"
    data=json.loads(path.read_bytes())
    if (data["selection"]!=base.sha(HERE/"selection.json") or
        any(any(a[k]!=v for k,v in b.items()) for a,b in zip(data["instances"],cases(i),strict=True))):
        raise RuntimeError("input panel changed")
    jobs=order(data["instances"])
    cpus = base.cores()
    if len(cpus)!=base.WORKERS:
        raise RuntimeError("insufficient cores")
    root = base.WORK/f"results11-{i}"
    root.mkdir(exist_ok=True)
    env = dict(freeze=base.sha(stamp),runner=base.sha(Path(__file__)),inputs=base.sha(path),
               cpus=cpus,shard=i,order_seed=SEED)
    if (root/"env.json").exists() and json.loads((root/"env.json").read_bytes())!=env:
        raise RuntimeError("changed environment")
    base.save(root/"env.json",env)
    queue = Queue()
    for task in jobs:
        queue.put(task)
    def lane(cpu):
        while True:
            try:
                case,engine=queue.get_nowait()
            except Empty:
                return
            gbd=case["gbd"]
            dest=root/f"{gbd}-{engine}.json"
            if dest.exists():
                continue
            base.capacity()
            cmd = ["systemd-run","--user","--scope","-q","-p",f"MemoryMax={base.CAP}",
                   "-p","MemorySwapMax=0","-p","OOMPolicy=continue","--","nice","-n","15",
                   sys.executable,"-B","-m","np.benchmarks.atlas11.run","worker",engine,gbd,
                   case["sha256"],str(cpu)]
            start=datetime.now(timezone.utc).isoformat()
            p=subprocess.run(cmd,capture_output=True,text=True,timeout=base.TIME+base.CHECK+180)
            if p.returncode:
                raise RuntimeError(p.stderr[-600:])
            r=json.loads(p.stdout)
            if r["status"] in ("SAT","UNSAT") and r["status"].lower()!=case["result"]:
                raise RuntimeError("inconsistent result")
            r.update(engine=engine,gbd=gbd,cpu=cpu,family=case["family"],start=start,
                     end=datetime.now(timezone.utc).isoformat())
            base.save(dest,r)
            print(gbd,engine,r["status"],round(r["seconds"],4),flush=True)
    with ThreadPoolExecutor(len(cpus)) as pool:
        list(pool.map(lane,cpus))
    rows=[json.loads((root/f"{c['gbd']}-{e}.json").read_bytes()) for c,e in jobs]
    base.save(base.WORK/f"results11-{i}.json",dict(environment=env,records=rows))


if __name__=="__main__":
    if sys.argv[1]=="freeze":
        with (HERE/"freeze.json").open("x") as f:
            print(json.dumps(identity(),indent=2),file=f)
    elif sys.argv[1]=="worker":
        print(json.dumps(worker(*sys.argv[2:5],int(sys.argv[5]))))
    else:
        launch(int(sys.argv[1]))
