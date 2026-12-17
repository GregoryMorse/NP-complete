"""Post-panel experiment. Five seconds of Atlas, then a cold Kissat restart."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
from random import Random
import subprocess
import sys
import tempfile
import time

from np.benchmarks.blind25 import trial
from np.benchmarks.blind25.data import WORK, cnf, sha
from .report import read, require
from .run import SMALL, capacity, now, physical_cores, save, source_ids

MODULE = "np.benchmarks.atlas04.handoff"
HERE = Path(__file__).parent
SEED, WORKERS, LIMIT, FIRST = 410053, 20, 30, 5
ENGINES = ("atlas", "kissat", "handoff")


def schedule():
    # Keep one seed across all 40 retired instances, including known failures.
    rng = Random(SEED)
    cases = json.loads((HERE.parent/"blind25/selection.json").read_bytes())["instances"]
    blocks = [(r, rng.sample(ENGINES, 3)) for r in cases]
    rng.shuffle(blocks)
    return blocks


def worker(gbd, cpu, engine):
    import resource
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    os.sched_setaffinity(0, {cpu})
    group = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    def stat(key):
        return (group/("memory."+key)).read_text().strip()
    require(0 <= SMALL-int(stat("max")) < os.sysconf("SC_PAGE_SIZE") and int(stat("swap.max")) == 0,
            "unbounded worker")
    src = cnf(gbd)
    require(sha(src) == read("regression")["environment"]["inputs"][gbd], "input changed")
    stages = []
    def attempt(program, budget):
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            row = trial.solve(program, src, 0, Path(tmp), deadline=budget)
            row.pop("solve_peak_bytes")
            row.pop("par2")
            stages.append(dict(engine=program, budget=budget, **row))
    start = time.perf_counter()
    if engine == "handoff":
        attempt("atlas", FIRST)
        # Charge process teardown and temporary-file cleanup to the common budget.
        # An invalid answer, crash or failed proof checker never triggers a retry.
        if stages[0]["status"] == "TIMEOUT":
            remaining = LIMIT - (time.perf_counter()-start)
            if remaining > 0:
                attempt("kissat", remaining)
    else:
        attempt(engine, LIMIT)
    last = stages[-1]
    elapsed = LIMIT - last["budget"] + last["seconds"] if len(stages) == 2 else last["seconds"]
    kills = int(dict(line.split() for line in stat("events").splitlines())["oom_kill"])
    status = "OOM" if kills else last["status"]
    return dict(status=status, stages=stages, seconds=elapsed,
                par2=elapsed if status in ("SAT","UNSAT") else 2*LIMIT, oom=kills,
                cgroup_peak=int(stat("peak")),
                max_rss_bytes=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss*1024)


def run():
    import fcntl
    guard = (WORK/"active04.lock").open("a+b")
    fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
    cores = physical_cores()[-WORKERS:]
    require(len(cores) == WORKERS, "insufficient cores")
    frozen = read("freeze")
    require(source_ids() == frozen["sources"] and trial.tools() == frozen["tools"] and
            sha(Path(trial.__file__)) == frozen["reference"], "toolchain changed")
    blocks = schedule()
    meta = dict(freeze=sha(HERE/"freeze.json"), script=sha(Path(__file__)), cpus=cores,
                cap=SMALL, limit=LIMIT, first=FIRST, seed=0, order_seed=SEED)
    folder = WORK/"handoff04"
    folder.mkdir(exist_ok=True)
    config = folder/"meta.json"
    if config.exists():
        require(json.loads(config.read_bytes()) == meta, "configuration changed")
    save(config, meta)

    def lane(i):
        for case, order in blocks[i::WORKERS]:
            for engine in order:
                path = folder / f"{case['gbd']}-{engine}.json"
                if path.exists():
                    continue
                capacity(WORKERS, SMALL)
                start = now()
                cmd = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={SMALL}",
                       "-p", "MemorySwapMax=0", "-p", "OOMPolicy=continue", "--", "nice", "-n", "15",
                       sys.executable, "-B", "-m", MODULE, "--worker", case["gbd"], str(cores[i]), engine]
                p = subprocess.run(cmd, text=True, capture_output=True, timeout=LIMIT+420)
                require(not p.returncode, p.stderr[-900:])
                result = json.loads(p.stdout)
                if result["status"] in ("SAT","UNSAT"):
                    require(result["status"].lower() == case["result"], "reference mismatch")
                save(path, dict(gbd=case["gbd"], family=case["family"], cpu=cores[i],
                                engine=engine, start=start, end=now(), **result))
                print(engine, case["gbd"][:8], result["status"], flush=True)
    with ThreadPoolExecutor(WORKERS) as pool:
        list(pool.map(lane, range(WORKERS)))
    rows = [json.loads((folder/f"{case['gbd']}-{e}.json").read_bytes())
            for case, order in blocks for e in order]
    save(folder/"results.json", dict(environment=meta, records=rows))
    print(Counter((r["engine"],r["status"]) for r in rows))


if __name__ == "__main__":
    if len(sys.argv) == 5 and sys.argv[1] == "--worker":
        print(json.dumps(worker(sys.argv[2], int(sys.argv[3]), sys.argv[4])))
    elif len(sys.argv) == 1:
        run()
    else:
        raise SystemExit("use without arguments")
