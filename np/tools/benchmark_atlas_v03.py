"""Linux engineering regression. Run from repository root with cgroup v2."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import json
import lzma
import os
from pathlib import Path
import random
import resource
import subprocess
import sys
import tempfile
import time

from np.benchmarks.blind25.data import WORK, cnf, fetch, locked, selection, sha
from np.benchmarks.blind25.memory_study import BUDGETS, WORKERS, cores, require_idle
from np.benchmarks.blind25.run import atomic_write, digest
from np.native_sat.bench import verify_lrat, verify_model
from np.native_sat.build import WORK as BIN, HERE
from np.native_sat.public import MANIFEST, DATA, obtain

ROOT = WORK/"atlas03"
MODULE = "np.tools.benchmark_atlas_v03"
PROGRAMS = {"cadical":BIN/"cadical", "v02":BIN/"atlas02", "v03":BIN/"atlas-sat"}
FLAGS = {"cadical":["-q","--no-binary","--modelalllits","--lrat"], "v02":["--lrat"], "v03":["--lrat"]}


def inputs():
    cases = {}
    family = {r["gbd"]:r for r in selection()["instances"]}
    for r in locked():
        if r["bytes"]>=100_000_000:
            g = r["gbd"]
            fetch(g,r,True)
            cases[g] = dict(family=family[g]["family"],expected=family[g]["result"],sha256=r["sha256"])
    DATA.mkdir(parents=True,exist_ok=True)
    for r in json.loads(MANIFEST.read_bytes())["main2025"]:
        if r["family"] not in ("p-center","tseitin-formulas"):
            continue
        g = r["gbd"]
        archive = DATA/(g+".cnf.xz")
        obtain("https://benchmark-database.de/file/"+g,archive,r["sha256"],True)
        with lzma.open(archive) as f:
            cnf(g).write_bytes(f.read(180_000_001))
        cases[g] = dict(family=r["family"],expected="unsat",sha256=sha(cnf(g)))
    return cases


def jobs(cases):
    rng = random.Random(303)
    groups = []
    for g,c in cases.items():
        name = c["family"]
        if name=="tseitin-formulas":
            groups.append([(g,0,"v03",BUDGETS[1])])
            continue
        for cap,n in (([(BUDGETS[0],5)] if name=="p-center" else
                       [(BUDGETS[0],1)]+([(BUDGETS[1],3)] if name=="graceful-production" else []))):
            for seed in range(n):
                order = list(PROGRAMS)
                rng.shuffle(order)
                groups.append([(g,seed,e,cap) for e in order])
    return groups


def worker(g, seed, engine, cap, cpu):
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    os.sched_setaffinity(0,{cpu})
    cg = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    def mem(key):
        return (cg/("memory."+key)).read_text().strip()
    if not 0 <= cap-int(mem("max"))<4096 or int(mem("swap.max"))!=0:
        raise RuntimeError("unbounded scope")
    env = json.loads((ROOT/"environment.json").read_bytes())
    src,exe = cnf(g),PROGRAMS[engine]
    meta = env["cases"][g]
    if sha(src)!=meta["sha256"] or sha(exe)!=env["binaries"][engine]:
        raise ValueError("changed input or solver")
    with tempfile.TemporaryDirectory(dir=ROOT) as folder:
        proof = Path(folder)/"proof.lrat"
        cmd = [exe,*FLAGS[engine],f"--seed={seed}",src,proof]
        start = time.perf_counter()
        try:
            proc = subprocess.run(cmd,capture_output=True,timeout=30)
        except subprocess.TimeoutExpired:
            proc = None
        dt = time.perf_counter()-start
        result = dict(gbd=g,engine=engine,seed=seed,cap=cap,cpu=cpu,seconds=round(dt,6),
                      peak=int(mem("peak")),max_rss=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss*1024,
                      status="TIMEOUT",exit_code=None if proc is None else proc.returncode)
        if proc and dt<=30:
            if proc.returncode in (10,20):
                expected = "SAT" if proc.returncode==10 else "UNSAT"
                lines = proc.stdout.decode("ascii").splitlines()
                if [x for x in lines if x.startswith("s ")]!=["s "+expected+"ISFIABLE"] or expected.lower()!=meta["expected"]:
                    raise ValueError("wrong answer or solver output")
                start = time.perf_counter()
                if proc.returncode==10:
                    verify_model(src.read_bytes(),lines)
                else:
                    verify_lrat(src,proof,timeout=300)
                    result.update(proof_sha256=sha(proof),proof_bytes=proof.stat().st_size)
                result.update(status=expected,check_seconds=round(time.perf_counter()-start,6))
                for line in lines:
                    if line.startswith("c path "):
                        fields = line.split()[1:]
                        result["stats"] = {k:v if k=="path" else int(v)
                                           for k,v in zip(fields[::2],fields[1::2],strict=True)}
            else:
                result["status"] = "ERROR"
        events = dict(line.split() for line in mem("events").splitlines())
        result["oom_kills"] = int(events["oom_kill"])
        if result["oom_kills"] and result["status"] in ("SAT","UNSAT"):
            raise ValueError("OOM during verified result")
        return result


def launch(task, cpu):
    require_idle()
    cmd = ["systemd-run","--user","--scope","-q","-p",f"MemoryMax={task[3]}",
           "-p","MemorySwapMax=0","-p","OOMPolicy=continue","--","nice","-n","15",
           sys.executable,"-B","-m",MODULE,"--worker",*map(str,task),str(cpu)]
    proc = subprocess.run(cmd,text=True,capture_output=True,timeout=510)
    if proc.returncode:
        raise RuntimeError(proc.stderr[-1000:])
    return json.loads(proc.stdout)


def run():
    import fcntl
    ROOT.mkdir(exist_ok=True,parents=True)
    guard = (ROOT/"active.lock").open("a+b")
    fcntl.flock(guard,fcntl.LOCK_EX|fcntl.LOCK_NB)
    print(require_idle(),flush=True)
    cases = inputs()
    groups = jobs(cases)
    cpus = cores()
    config = dict(cases=cases,cpus=cpus,flags=FLAGS,plan=digest(groups),driver=sha(Path(__file__)),
                  binaries={k:sha(v) for k,v in {**PROGRAMS,"checker":BIN/"lrat-check"}.items()},
                  sources={f.name:sha(f) for f in HERE.iterdir() if f.suffix in (".cpp",".hpp")},
                  compiler=subprocess.check_output(["g++","--version"],text=True).splitlines()[0])
    path = ROOT/"environment.json"
    if path.exists() and json.loads(path.read_bytes())!=config:
        raise ValueError("changed protocol")
    atomic_write(path,config)

    def group(index):
        for j,task in enumerate(groups[index]):
            row = ROOT/f"{index:03}-{j}.json"
            if row.exists():
                continue
            record = launch(task,cpus[index%WORKERS])
            atomic_write(row,record)
            print(index,task[2],record["status"],record["seconds"],record["peak"],flush=True)

    def lane(k):
        for i in range(k,len(groups),WORKERS):
            if cases[groups[i][0][0]]["family"] not in ("p-center","tseitin-formulas"):
                group(i)

    # Keep the short and proof-heavy controls free from other worker load.
    for i,grp in enumerate(groups):
        if cases[grp[0][0]]["family"] in ("p-center","tseitin-formulas"):
            group(i)
    with ThreadPoolExecutor(WORKERS) as pool:
        list(pool.map(lane,range(WORKERS)))
    records = [json.loads(p.read_bytes()) for p in sorted(ROOT.glob("???-?.json"))]
    if [(r["gbd"],r["seed"],r["engine"],r["cap"]) for r in records]!=[t for grp in groups for t in grp]:
        raise ValueError("incomplete or changed plan")
    atomic_write(ROOT/"engineering.json",dict(environment=config,records=records))


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--worker",nargs=5)
    args = cli.parse_args()
    if args.worker:
        g,s,e,b,c = args.worker
        print(json.dumps(worker(g,int(s),e,int(b),int(c))))
    else:
        run()
