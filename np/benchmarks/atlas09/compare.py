"""Retired-panel ablation. Run from a clean 852a91f tree with this module added."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import json
from pathlib import Path
from queue import Queue, Empty
from random import Random
import subprocess
import sys
from unittest.mock import patch

from np.benchmarks.atlas08 import run as base

CONFIGS = {"cadical":("stock","cadical"), "factor":("factor","cadical"),
           "auto-c":("auto","cadical"), "auto-k":("auto","kissat"), "auto-a":("auto","kissat")}
SEED = 901726
HERE = Path(__file__).resolve().parent


def order(rows):
    orders = [(r, Random(SEED+int(r["gbd"],16)).sample(list(CONFIGS),len(CONFIGS))) for r in rows]
    return [(r,o[i]) for i in range(len(CONFIGS)) for r,o in orders]


def worker(engine,gbd,digest,cpu):
    # Keep the frozen cgroup checks, timers, certificate checks and scoring.
    # Each worker runs once. Only its mode and fallback are overridden.
    mode,backend = CONFIGS[engine]
    original = base.rewrite.solve
    def configured(src,dest,old_mode,old_backend,**kw):
        return original(src,dest,mode,backend,**kw)
    with patch.object(base.rewrite,"solve",configured):
        # The existing AE adapter substitutes the executable behind the
        # Kissat command line. Successful rewrites still call CaDiCaL.
        return base.job("ae" if engine=="auto-a" else "cadical",gbd,digest,cpu)


def launch(i):
    import fcntl
    # Rebuilds stamp CaDiCaL with __DATE__ and __TIME__. Keep the new
    # manifest separately and check all remaining hashes against 0.8.
    stamp = HERE/"comparison-freeze.json"
    frozen = base.identity()
    old = json.loads(base.FREEZE.read_bytes())
    old["binaries"]["cadical"] = frozen["binaries"]["cadical"]
    if frozen!=old or json.loads(stamp.read_bytes())!=frozen:
        raise RuntimeError("comparison build changed")
    guard = (base.WORK/"active08.lock").open("a+b")
    fcntl.flock(guard,fcntl.LOCK_EX | fcntl.LOCK_NB)
    path = base.HERE/f"inputs{i}.json"
    cases = json.loads(path.read_bytes())["instances"]
    jobs = order(cases)
    cpus = base.cores()
    if len(cpus)!=base.WORKERS:
        raise RuntimeError("insufficient cores")
    root = base.WORK/f"compare{i}"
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
                   sys.executable,"-B","-m","np.benchmarks.atlas09.compare","worker",engine,gbd,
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
    base.save(base.WORK/f"compare{i}.json",dict(environment=env,records=rows))


if __name__=="__main__":
    if sys.argv[1]=="worker":
        print(json.dumps(worker(*sys.argv[2:5],int(sys.argv[5]))))
    else:
        launch(int(sys.argv[1]))
