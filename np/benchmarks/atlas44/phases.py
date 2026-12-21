"""Matched one-option CaDiCaL controls on the 15 SAT disagreements. Linux only."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile

from np.benchmarks.atlas08.run import save
from np.benchmarks.blind25.data import cnf
from np.native_sat import route
from np.native_sat.build import sha
from .inputs import cases, SWINGS
from np.benchmarks.atlas43.report import read


ARMS = {"default":[], "target0":["--target=0"], "target2":["--target=2"],
        "rephase0":["--rephase=0"], "rephase2":["--rephase=2"],
        "no-walk":["--no-walk"], "no-lucky":["--no-lucky"]}
CAP = 4_000_000_000
SEEDS = (0, 1, 2)


def order(g,seed):
    return sorted(ARMS,key=lambda name:sha256(f"44/{g}/{seed}/{name}".encode()).digest())


def blocks(shard):
    return [(i,s) for j,i in enumerate(SWINGS) for s in SEEDS if (j+s)%2==shard]


def worker(i,s,a,cpu):
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    os.sched_setaffinity(0,{cpu})
    group=Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    def stat(key):
        return int((group/("memory."+key)).read_text())
    if not 0<=CAP-stat("max")<os.sysconf("SC_PAGE_SIZE") or stat("swap.max"):
        raise RuntimeError("memory guard")
    route.FLAGS["cadical"]=route.FLAGS["cadical"]+ARMS[a]
    g=cases[i]["gbd"]
    with tempfile.TemporaryDirectory(dir=".") as name:
        try:
            t=route.solve(cnf(g),Path(name)/"out",front_ms=0,seconds=60,seed=s,
                          proof_mode="binary-drop",check_seconds=180)
        except RuntimeError:
            if not int(dict(line.split() for line in (group/"memory.events").read_text().splitlines())["oom_kill"]):
                raise
            t=dict(status="OOM")
        if t["status"] not in ("SAT","TIMEOUT","OOM") or (t["status"]=="SAT" and t["certificate"]!="model"):
            raise RuntimeError(t)
        return dict(gbd=g,index=i,seed=s,arm=a,cpu=cpu,status=t["status"],
                    checked=t.get("certificate"),seconds=t.get("seconds"),
                    check_s=t.get("check_seconds"),peak=stat("peak"))


def block(item):
    j,(i,s)=item
    cpu=32+j
    trials=[]
    for a in order(cases[i]["gbd"],s):
        path=Path(f"trial-{i}-{s}-{a}.json")
        if not path.exists():
            cmd=["systemd-run","--user","--scope","-q","-p",f"MemoryMax={CAP}",
                 "-p","MemorySwapMax=0","-p","OOMPolicy=continue","--","nice","-n","15",
                 sys.executable,"-B","-m","np.benchmarks.atlas44.phases","worker",
                 str(i),str(s),a,str(cpu)]
            t=json.loads(subprocess.check_output(cmd,timeout=330))
            save(path,t)
            print("done",i,s,a,flush=True)
        t=json.loads(path.read_bytes())
        if (t["index"],t["gbd"],t["seed"],t["arm"],t["cpu"])!=(i,cases[i]["gbd"],s,a,cpu):
            raise RuntimeError("trial mismatch")
        trials.append(t)
    return trials


def run(shard):
    jobs=blocks(shard)
    total=int(Path("/proc/meminfo").read_text().split("MemTotal:")[1].split()[0])*1024
    if (2*(CAP*len(jobs)+20_000_000_000)>total or os.getloadavg()[0]>12 or
        len({Path(f"/sys/devices/system/cpu/cpu{32+j}/topology/thread_siblings_list").read_text()
             for j in range(len(jobs))})!=len(jobs)):
        raise RuntimeError("host or core guard")
    binary=sha(route.BINARIES["cadical"])
    if binary!=read("freeze")["binaries"]["solver"]:
        raise RuntimeError("solver drift")
    for i in SWINGS:
        if sha(cnf(cases[i]["gbd"]))!=cases[i]["sha256"]:
            raise RuntimeError("CNF drift")
    with ThreadPoolExecutor(len(jobs)) as pool:
        trials=[r for group in pool.map(block,enumerate(jobs)) for r in group]
    save(Path("phase.json"),dict(shard=shard,binary=binary,runner=sha(Path(__file__)),
                                 cap=CAP,seconds=60,arms=ARMS,trials=trials))


if __name__=="__main__":
    if sys.argv[1]=="worker":
        _,_,i,s,a,cpu=sys.argv
        print(json.dumps(worker(int(i),int(s),a,int(cpu))))
    else:
        run(int(sys.argv[1]))
