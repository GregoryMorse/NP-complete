"""Separate Linux cgroup experiment on every panel input of at least 100 MB."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import platform
import random
import shutil
import subprocess
import sys
import tempfile
import time

from .data import HERE, LOCK, WORK, cnf, fetch, locked, selection, sha
from .run import REVISION, SOURCES, atomic_write, digest, now, schedule
from .trial import CHECK_TIMEOUT, ENGINES, FLAGS, TIMEOUT, solve, tools

BUDGETS = (1_800_000_000, 12_000_000_000)
WORKERS = 6
ROOT = WORK / "memory-pairs"
MODULE = "np.benchmarks.blind25.memory_study"


def pairs():
    ids = {x["gbd"] for x in locked() if x["bytes"] >= 100_000_000}
    rng = random.Random(202512)
    tasks = []
    for gbd, seed, engine in schedule():
        if gbd in ids:
            order = list(BUDGETS)
            rng.shuffle(order)
            tasks.append([(gbd, seed, engine, cap) for cap in order])
    return tasks


def capacity():
    mem = {r.split(":")[0]: int(r.split()[1])*1024 for r in Path("/proc/meminfo").read_text().splitlines()
           if r.startswith(("MemTotal:", "MemAvailable:"))}
    return dict(total=mem["MemTotal"], available=mem["MemAvailable"], cpus=len(os.sched_getaffinity(0)),
                load=os.getloadavg()[0], disk=shutil.disk_usage(WORK).free)


def require_idle():
    state = capacity()
    reserve = WORKERS*max(BUDGETS) + 2_000_000_000
    if (state["total"] < 2*reserve or state["cpus"] < 4*WORKERS
            or state["disk"] < 50_000_000_000):
        raise RuntimeError("insufficient machine capacity")
    for _ in range(60):
        if state["available"] >= 0.7*state["total"] and state["load"] < state["cpus"]/4:
            return state
        time.sleep(30)
        state = capacity()
    raise RuntimeError("server busy, resume later")


def worker(gbd, seed, engine, cap, cpu):
    import resource
    resource.setrlimit(resource.RLIMIT_CORE, (0,0))
    os.sched_setaffinity(0, {cpu})
    cgroup = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    def stat(name):
        return (cgroup / ("memory."+name)).read_text().strip()
    applied = int(stat("max"))
    if cap not in BUDGETS or not 0 <= cap-applied < os.sysconf("SC_PAGE_SIZE") or int(stat("swap.max")):
        raise RuntimeError("missing cgroup limit")
    src = cnf(gbd)
    if sha(src) != next(x["sha256"] for x in locked() if x["gbd"] == gbd):
        raise RuntimeError("changed input")
    with tempfile.TemporaryDirectory(dir=ROOT) as temp:
        row = solve(engine, src, seed, Path(temp))
        del row["solve_peak_bytes"]  # Windows Job Object counter is unavailable here.
        events = {k:int(n) for k,n in (s.split() for s in stat("events").splitlines())}
        row.update(cgroup_peak=int(stat("peak")), cgroup_limit=applied,
                   child_maxrss=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss*1024,
                   oom_kill=events["oom_kill"], cpu=cpu)
    print(json.dumps(row))


def invoke(task, cpu):
    gbd, seed, engine, cap = task
    cmd = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={cap}", "-p", "MemorySwapMax=0", "-p", "OOMPolicy=continue",
           "--", "nice", "-n", "15", sys.executable, "-B", "-m", MODULE, "--worker", *map(str,task), str(cpu)]
    started = now()
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=TIMEOUT+CHECK_TIMEOUT+180)
    if proc.returncode:
        raise RuntimeError(f"scope failed ({proc.returncode}): {proc.stderr[-1000:]}")
    row = json.loads(proc.stdout)
    row.update(gbd=gbd, seed=seed, engine=engine, budget=cap, started=started, finished=now())
    return row


def cores():
    selected = {}
    for cpu in sorted(os.sched_getaffinity(0)):
        sibling = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text()
        selected.setdefault(sibling,cpu)
    if len(selected) < WORKERS:
        raise RuntimeError("not enough separate cores")
    return list(selected.values())[-WORKERS:]


def configuration():
    return dict(atlas=REVISION, sources={p:sha(HERE/p) for p in (*SOURCES,"memory_study.py")},
                input_sha256=sha(LOCK), tasks_sha256=digest(pairs()), compiler=json.loads((WORK/"build.json").read_bytes()),
                tools=tools(), flags=FLAGS, timeout=TIMEOUT, check_timeout=CHECK_TIMEOUT, workers=WORKERS,
                cpus=cores(), linux=platform.release(), python=platform.python_version())


def run():
    import fcntl
    ROOT.mkdir(exist_ok=True, parents=True)
    guard = (ROOT/"active.lock").open("a+b")
    fcntl.flock(guard,fcntl.LOCK_EX|fcntl.LOCK_NB)
    print("capacity",require_idle(),flush=True)
    for row in locked():
        if row["bytes"] >= 100_000_000:
            fetch(row["gbd"], row, True)
    tasks = pairs()
    config = configuration()
    meta = ROOT/"environment.json"
    if meta.exists() and json.loads(meta.read_bytes()) != config:
        raise ValueError("configuration changed")
    atomic_write(meta,config)
    labels = {x["gbd"]: x["result"] for x in selection()["instances"]}

    def lane(i):
        cpu = config["cpus"][i]
        for j in range(i,len(tasks),WORKERS):
            for k, task in enumerate(tasks[j]):
                index = 2*j+k
                path = ROOT/f"{index:04}.json"
                if path.exists():
                    continue
                require_idle()
                if tools() != config["tools"]:
                    raise ValueError("binaries changed")
                row = invoke(task,cpu)
                if row["status"] in ("SAT","UNSAT") and row["status"].lower() != labels[task[0]]:
                    raise ValueError("verified outcome disagrees with public label")
                atomic_write(path,row)
                print(index,*task,row["status"],row["seconds"],row["oom_kill"],flush=True)

    with ThreadPoolExecutor(WORKERS) as pool:
        list(pool.map(lane,range(WORKERS)))
    rows = [json.loads((ROOT/f"{i:04}.json").read_bytes()) for i in range(2*len(tasks))]
    report = dict(configuration=config,records=rows)
    summarize(report)
    atomic_write(ROOT/"linux.json",report)


def summarize(report):
    tasks = pairs()
    cfg, rows = report["configuration"], report["records"]
    if (len(rows)!=2*len(tasks) or cfg["tasks_sha256"]!=digest(tasks) or cfg["input_sha256"]!=sha(LOCK)
            or cfg["atlas"]!=REVISION or cfg["sources"]!={p:sha(HERE/p) for p in (*SOURCES,"memory_study.py")}
            or cfg["flags"]!=FLAGS or cfg["timeout"]!=TIMEOUT or cfg["check_timeout"]!=CHECK_TIMEOUT):
        raise ValueError("wrong protocol")
    labels = {x["gbd"]: x["result"].upper() for x in selection()["instances"]}
    for index,row in enumerate(rows):
        task = tasks[index//2][index%2]
        if (tuple(row[k] for k in ("gbd","seed","engine","budget"))!=task
                or row["cpu"]!=cfg["cpus"][(index//2)%WORKERS]
                or not 0 <= row["budget"]-row["cgroup_limit"] < 4096
                or not 0 < row["cgroup_peak"] or row["started"] > row["finished"]
                or (index%2 and row["started"] < rows[index-1]["finished"])):
            raise ValueError("bad pairing or cgroup record")
        status = row["status"]
        if status in ("SAT","UNSAT"):
            cert = "model" if status=="SAT" else ("LRAT" if "--lrat" in FLAGS[row["engine"]] else "DRAT")
            if (labels[row["gbd"]]!=status or row["certificate"]!=cert or row["oom_kill"]
                    or row["seconds"]>TIMEOUT or row["check_seconds"]<0 or row["par2"]!=row["seconds"]
                    or len(row["answer_sha256"])!=64 or (status=="UNSAT" and len(row["proof_sha256"])!=64)):
                raise ValueError("invalid verified answer")
        elif status not in {"ERROR","UNKNOWN","TIMEOUT","CHECK_TIMEOUT","UNVERIFIED"} or row["par2"]!=2*TIMEOUT:
            raise ValueError("invalid miss")
    for engine in ENGINES:
        for cap in BUDGETS:
            batch = [r for r in rows if r["engine"]==engine and r["budget"]==cap]
            print(engine,cap,dict(Counter(r["status"] for r in batch)), "OOM kills",sum(r["oom_kill"] for r in batch))


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--worker",nargs=5)
    cli.add_argument("--verify",type=Path)
    args = cli.parse_args()
    if args.worker:
        g,s,e,b,c = args.worker
        worker(g,int(s),e,int(b),int(c))
    elif args.verify:
        summarize(json.loads(args.verify.read_bytes()))
    else:
        run()
