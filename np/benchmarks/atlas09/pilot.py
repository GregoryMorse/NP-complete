"""Evaluate the combined 0.9 frontend on retired inputs, separate from the 0.8 ablation."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import json
from pathlib import Path
import subprocess
import sys
from unittest.mock import patch

from np.benchmarks.atlas08 import run as base

HERE=Path(__file__).resolve().parent


def identity():
    obj=base.identity()
    obj["policy"]="Atlas 0.9 auto with AE fallback, original input checks"
    obj["engines"]=["atlas09"]
    obj["sources"]["np/benchmarks/atlas09/pilot.py"]=base.sha(Path(__file__))
    del obj["order_seed"]
    return obj


def worker(gbd,digest,cpu):
    original=base.rewrite.solve
    def configured(src,dest,mode,backend,**kw):
        return original(src,dest,mode,"ae",**kw)
    with patch.object(base.rewrite,"solve",configured):
        return base.job("atlas",gbd,digest,cpu)


def launch(i):
    import fcntl
    guard=(base.WORK/"active08.lock").open("a+b")
    fcntl.flock(guard,fcntl.LOCK_EX | fcntl.LOCK_NB)
    stamp=HERE/"pilot-freeze.json"
    if identity()!=json.loads(stamp.read_bytes()):
        raise RuntimeError("pilot build changed")
    path=base.HERE/f"inputs{i}.json"
    cases=json.loads(path.read_bytes())["instances"]
    cpus=base.cores()
    if len(cpus)!=base.WORKERS:
        raise RuntimeError("insufficient cores")
    root=base.WORK/f"pilot{i}"
    root.mkdir(exist_ok=True)
    env=dict(freeze=base.sha(stamp),inputs=base.sha(path),cpus=cpus,shard=i)
    if (root/"env.json").exists() and json.loads((root/"env.json").read_bytes())!=env:
        raise RuntimeError("changed environment")
    base.save(root/"env.json",env)
    def lane(index):
        cpu=cpus[index]
        for c in cases[index::len(cpus)]:
            dest=root/(c["gbd"]+".json")
            if dest.exists():
                continue
            base.capacity()
            start=datetime.now(timezone.utc).isoformat()
            cmd=["systemd-run","--user","--scope","-q","-p",f"MemoryMax={base.CAP}",
                 "-p","MemorySwapMax=0","-p","OOMPolicy=continue","--","nice","-n","15",
                 sys.executable,"-B","-m","np.benchmarks.atlas09.pilot","worker",
                 c["gbd"],c["sha256"],str(cpu)]
            p=subprocess.run(cmd,capture_output=True,text=True,timeout=base.TIME+base.CHECK+180)
            if p.returncode:
                raise RuntimeError(p.stderr[-600:])
            r=json.loads(p.stdout)
            if r["status"] in ("SAT","UNSAT") and r["status"].lower()!=c["result"]:
                raise RuntimeError("inconsistent result")
            r.update(engine="atlas09",cpu=cpu,gbd=c["gbd"],family=c["family"],start=start,
                     end=datetime.now(timezone.utc).isoformat())
            base.save(dest,r)
            print(c["family"],r["stage"],r["status"],round(r["seconds"],4),flush=True)
    with ThreadPoolExecutor(len(cpus)) as pool:
        list(pool.map(lane,range(len(cpus))))
    rows=[json.loads((root/(c["gbd"]+".json")).read_bytes()) for c in cases]
    base.save(base.WORK/f"pilot{i}.json",dict(environment=env,records=rows))


if __name__=="__main__":
    if sys.argv[1]=="worker":
        print(json.dumps(worker(*sys.argv[2:4],int(sys.argv[4]))))
    elif sys.argv[1]=="freeze":
        with (HERE/"pilot-freeze.json").open("x") as f:
            print(json.dumps(identity(),indent=2),file=f)
    else:
        launch(int(sys.argv[1]))
