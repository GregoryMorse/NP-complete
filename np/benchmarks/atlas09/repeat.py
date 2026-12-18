"""Repeat all 44 factor controls with projection and RAT ordering on the clock."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path
import json
import subprocess
import sys
from unittest.mock import patch

from np.benchmarks.atlas08 import run as base
from .pilot import HERE


def trial(gbd,digest,cpu):
    original=base.rewrite.solve
    def configured(src,dest,mode,backend,**kw):
        return original(src,dest,"factor","cadical",**kw)
    with patch.object(base.rewrite,"solve",configured):
        return base.job("cadical",gbd,digest,cpu)


def launch(i):
    import fcntl
    guard=(base.WORK/"active08.lock").open("a+b")
    fcntl.flock(guard,fcntl.LOCK_EX | fcntl.LOCK_NB)
    path=base.HERE/f"inputs{i}.json"
    cases=json.loads(path.read_bytes())["instances"]
    cpus=base.cores()
    if len(cpus)!=base.WORKERS:
        raise RuntimeError("insufficient cores")
    expected=json.loads((HERE/"pilot-freeze.json").read_bytes())["binaries"]
    if base.identity()["binaries"]!=expected:
        raise RuntimeError("changed executables")
    env=dict(inputs=base.sha(path),cpus=cpus,shard=i,sources={p.name:base.sha(p) for p in
        [Path(__file__),Path(base.rewrite.__file__),Path(base.rewrite.__file__).with_name("factor.py")]})
    def lane(index):
        cpu=cpus[index]
        rows=[]
        for c in cases[index::len(cpus)]:
            base.capacity()
            start=datetime.now(timezone.utc).isoformat()
            cmd=["systemd-run","--user","--scope","-q","-p",f"MemoryMax={base.CAP}",
                 "-p","MemorySwapMax=0","-p","OOMPolicy=continue","--","nice","-n","15",
                 sys.executable,"-B","-m","np.benchmarks.atlas09.repeat","worker",
                 c["gbd"],c["sha256"],str(cpu)]
            p=subprocess.run(cmd,capture_output=True,text=True,timeout=base.TIME+base.CHECK+180)
            if p.returncode:
                raise RuntimeError(p.stderr[-600:])
            r=json.loads(p.stdout)
            if r["status"] in ("SAT","UNSAT") and r["status"].lower()!=c["result"]:
                raise RuntimeError("inconsistent result")
            r.update(engine="factor-fixed",cpu=cpu,gbd=c["gbd"],family=c["family"],start=start,
                     end=datetime.now(timezone.utc).isoformat())
            rows.append(r)
            print(c["family"],r["status"],round(r["seconds"],4),flush=True)
        return rows
    with ThreadPoolExecutor(len(cpus)) as pool:
        rows={r["gbd"]:r for rs in pool.map(lane,range(len(cpus))) for r in rs}
    base.save(base.WORK/f"repeat{i}.json",dict(environment=env,records=[rows[c["gbd"]] for c in cases]))


if __name__=="__main__":
    if sys.argv[1]=="worker":
        print(json.dumps(trial(*sys.argv[2:4],int(sys.argv[4]))))
    else:
        launch(int(sys.argv[1]))
