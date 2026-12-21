"""Paired CaDiCaL trials on every known UNSAT input of study 43 (Linux)."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from np.benchmarks.atlas43 import run as base
from np.benchmarks.atlas43.report import read
from np.native_sat import route
from np.native_sat.build import sha
from .inputs import cases, UNSAT

LANES = 20
ARMS = ("default", "target2")


def capacity(n):
    mem = {a:int(b.split()[0])*1024 for a,b in
           (x.split(":",1) for x in Path("/proc/meminfo").read_text().splitlines())}
    cap = n*base.MEMORY+12_000_000_000
    if 2*cap > mem["MemTotal"] or mem["MemAvailable"] < cap+30_000_000_000:
        raise RuntimeError("memory guard")
    if os.getloadavg()[0]>12:
        raise RuntimeError("busy host")
    if len({Path(f"/sys/devices/system/cpu/cpu{32+j}/topology/thread_siblings_list").read_text()
            for j in range(n)}) != n:
        raise RuntimeError("SMT overlap")


def worker(i,s,a,cpu):
    if a=="target2":
        route.FLAGS["cadical"]=route.FLAGS["cadical"]+["--target=2"]
    solve = route.solve
    def backend(*args, **opts):
        opts.update(front_ms=0, seed=s)
        return solve(*args,**opts)
    route.solve = backend
    r = base.worker(i,"cadical",cpu)
    r.update(arm=a,seed=s)
    if r["status"] not in ("UNSAT","TIMEOUT","OOM","CHECK_OOM","CHECK_TIMEOUT"):
        raise ValueError(r)
    return r


def trial(module,i,s,a,cpu):
    path = Path(f"trial-{i}-{s}-{a}.json")
    if not path.exists():
        if shutil.disk_usage(".").free < 45_000_000_000:
            raise RuntimeError("low space")
        cmd = ["systemd-run","--user","--scope","-q","-p",f"MemoryMax={base.MEMORY}",
               "-p","MemorySwapMax=0","-p","OOMPolicy=continue","--","nice","-n","15",
               sys.executable,"-B","-m",module,"worker",str(i),str(s),a,str(cpu)]
        r = json.loads(subprocess.check_output(cmd,timeout=base.SOLVE+base.CHECK+120))
        base.base.save(path,r)
        print(i,s,a,r["status"],flush=True)
    r = json.loads(path.read_bytes())
    if (r["index"],r["seed"],r["arm"],r["cpu"],r["gbd"]) != (i,s,a,cpu,cases[i]["gbd"]):
        raise ValueError("receipt mismatch")
    return r


def run(shard):
    capacity(LANES)
    tools = dict(solver=route.BINARIES["cadical"],lrat=base.checker(True),decode=base.proof_io.DECODER)
    pins = {k:sha(f) for k,f in tools.items()}
    if not pins.items() <= read("freeze")["binaries"].items():
        raise ValueError("tool drift")
    ids = UNSAT[shard::2]
    for i in ids:
        if sha(base.cnf(cases[i]["gbd"]))!=cases[i]["sha256"]:
            raise ValueError("input drift")
    jobs = [(i,s) for s in (0,1) for i in ids]
    def lane(j):
        data = []
        for i,s in jobs[j::LANES]:
            first = int(sha256(cases[i]["gbd"].encode()).hexdigest(),16)%2 ^ s
            for a in ARMS[::1-2*first]:
                data.append(trial("np.benchmarks.atlas45.target",i,s,a,32+j))
        return data
    with ThreadPoolExecutor(LANES) as pool:
        trials = [r for group in pool.map(lane,range(LANES)) for r in group]
    base.base.save(Path("target.json"),dict(shard=shard,binaries=pins,runner=sha(Path(__file__)),
                    seconds=base.SOLVE,check=base.CHECK,cap=base.MEMORY,trials=trials))


if __name__=="__main__":
    if sys.argv[1]=="worker":
        _,_,i,s,a,cpu = sys.argv
        print(json.dumps(worker(int(i),int(s),a,int(cpu))))
    else:
        run(int(sys.argv[1]))
