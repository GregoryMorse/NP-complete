"""Recheck only memory kills after the primary archive has been finalized."""
from concurrent.futures import ThreadPoolExecutor
from collections import defaultdict
import json
import os
from pathlib import Path
import subprocess
import sys

from . import run

BYTES=12_000_000_000
LANES=9


def repeat(items):
    output=[]
    for row in items:
        i,a,cpu=row["index"],row["arm"],row["cpu"]
        cmd=["systemd-run","--user","--scope","-q","-p",f"MemoryMax={BYTES}",
             "-p","MemorySwapMax=0","-p","OOMPolicy=continue","--","nice","-n","15",
             sys.executable,"-B","-m","np.benchmarks.atlas43.memory","worker",str(i),a,str(cpu)]
        t=json.loads(subprocess.check_output(cmd,timeout=run.SOLVE+run.CHECK+90))
        print(i,a,t["status"],flush=True)
        output.append(t)
    return output


def main():
    if run.identity()!=json.loads(run.PLAN.read_bytes()):
        raise RuntimeError("primary toolchain changed")
    baseline=json.loads(run.OUT.read_bytes())
    inputs=json.loads(run.LOCK.read_bytes())
    if baseline["lock"]!=run.sha(run.LOCK) or inputs["plan"]!=run.sha(run.PLAN):
        raise RuntimeError("wrong archive")
    cap=int(Path("/proc/meminfo").read_text().split("MemTotal:")[1].split()[0])*1024
    if 2*(LANES*BYTES+2_000_000_000)>cap:
        raise RuntimeError("more than half of host")
    if len(baseline["trials"])!=180 or Path("memory.json").exists():
        raise RuntimeError("need a complete primary run and no secondary run")
    run.base.capacity()
    if os.getloadavg()[0]>16:
        raise RuntimeError("host busy")
    lanes=defaultdict(list)
    hashes={c["gbd"]:c["sha256"] for c in inputs["instances"]}
    for row in baseline["trials"]:
        if row["status"] in ("OOM","CHECK_OOM"):
            lanes[row["cpu"]].append(row)
    for g in {r["gbd"] for lane in lanes.values() for r in lane}:
        if run.sha(run.cnf(g))!=hashes[g]:
            raise RuntimeError("input drift")
    with ThreadPoolExecutor(LANES) as jobs:
        rows=[t for part in jobs.map(repeat,sorted(lanes.values(),key=lambda x:-len(x))) for t in part]
    run.base.save(Path("memory.json"),dict(primary=run.sha(run.OUT),bytes=BYTES,trials=rows))


if __name__=="__main__":
    if len(sys.argv)>1 and sys.argv[1]=="worker":
        run.MEMORY=BYTES
        print(json.dumps(run.worker(int(sys.argv[2]),sys.argv[3],int(sys.argv[4]))))
    else:
        main()
