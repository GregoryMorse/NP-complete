"""Paired, isolated Linux trials. Each block stays on one physical core."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
from random import Random
import shutil
import subprocess
import sys
import tempfile
import time

from np.benchmarks.blind25 import trial
from np.benchmarks.blind25.data import WORK, cnf, sha
from np.native_sat.build import HERE as NATIVE
from np.research.neon.support_census import inputs as retired

HERE = Path(__file__).parent
MODULE = "np.benchmarks.atlas04.run"
SMALL, LARGE = 1_800_000_000, 12_000_000_000
SEED = 410052
POLICY = {
    "pilot": (SMALL, 5, ("atlas", "cadical"), (0,)),
    "retired": (SMALL, 30, ("atlas", "without"), (0, 1, 2)),
    "fresh": (LARGE, 60, ("atlas", "plain", "cadical", "kissat", "ae"), (0,)),
}


def now():
    return datetime.now(timezone.utc).isoformat()


def save(path, value):
    pending = path.with_suffix(".pending")
    pending.write_text(json.dumps(value, indent=2)+"\n", encoding="utf-8")
    pending.replace(path)


def source_ids():
    return {p.name: sha(p) for p in sorted(NATIVE.iterdir())
            if p.suffix in (".hpp", ".cpp") or p.name == "build.py"}


def cases(fresh):
    if fresh:
        lock = json.loads((HERE/"inputs.json").read_bytes())
        if lock["selection"] != sha(HERE/"selection.json"):
            raise ValueError("panel changed")
        return [("fresh", item) for item in lock["instances"]]
    return [("pilot" if suite=="main2025" else "retired",
             dict(gbd=x["gbd"], family=x["family"], sha256=digest, result=x.get("result")))
            for suite, x, digest in retired()]


def schedule(panel):
    rng = Random(SEED)
    blocks = []
    for suite, case in panel:
        _, _, engines, seeds = POLICY[suite]
        for seed in seeds:
            blocks.append((suite, case, seed, rng.sample(engines, len(engines))))
    rng.shuffle(blocks)
    return blocks


def run_trial(suite, gbd, engine, seed, cpu, expected):
    import resource
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    os.sched_setaffinity(0, {cpu})
    cap, deadline, engines, seeds = POLICY[suite]
    if engine not in engines or seed not in seeds:
        raise ValueError("invalid trial")
    cg = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    def stat(key):
        return (cg/("memory."+key)).read_text().strip()
    if not 0 <= cap-int(stat("max")) < os.sysconf("SC_PAGE_SIZE") or int(stat("swap.max")):
        raise RuntimeError("unbounded job")
    src = cnf(gbd)
    if sha(src) != expected:
        raise ValueError("wrong DIMACS hash")
    if engine == "without":
        # One fresh Python process per trial. Change only this child's flags.
        trial.FLAGS["atlas"] = ["--no-support", "--lrat"]
        engine = "atlas"
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        result = trial.solve(engine, src, seed, Path(tmp), deadline=deadline)
        result.pop("solve_peak_bytes")
        events = dict(line.split() for line in stat("events").splitlines())
        result.update(oom=int(events["oom_kill"]), cgroup_peak=int(stat("peak")),
                      max_rss_bytes=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss*1024)
        if result["oom"]:
            result.update(status="OOM", par2=2*deadline)
    return result


def launch(suite, case, seed, engine, cpu):
    cap, limit, _, _ = POLICY[suite]
    cmd = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={cap}",
           "-p", "MemorySwapMax=0", "-p", "OOMPolicy=continue", "--", "nice", "-n", "15",
           sys.executable, "-B", "-m", MODULE, "--worker", suite, case["gbd"], engine,
           str(seed), str(cpu), case["sha256"]]
    start = now()
    p = subprocess.run(cmd, text=True, capture_output=True, timeout=limit+420)
    if p.returncode:
        raise RuntimeError(f"worker exit {p.returncode} {p.stderr[-900:]}")
    data = json.loads(p.stdout)
    if data["status"] in ("SAT", "UNSAT") and case.get("result") in ("sat", "unsat"):
        if data["status"].lower() != case["result"]:
            raise RuntimeError("verified certificate contradicts reference label")
    return dict(suite=suite, gbd=case["gbd"], family=case["family"], engine=engine,
                seed=seed, cap=cap, deadline=limit, cpu=cpu, start=start, end=now(), **data)


def physical_cores():
    groups = {}
    for cpu in sorted(os.sched_getaffinity(0)):
        siblings = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text()
        groups.setdefault(siblings, cpu)
    return list(groups.values())


def capacity(workers, cap):
    for _ in range(120):
        mem = {s.split(":")[0]: int(s.split()[1])*1024 for s in Path("/proc/meminfo").read_text().splitlines()
               if s.startswith(("MemTotal:", "MemAvailable:"))}
        if (workers*cap+2_000_000_000)*2 > mem["MemTotal"]:
            raise RuntimeError("more than half of RAM requested")
        if (mem["MemAvailable"] > mem["MemTotal"]*0.56 and
                os.getloadavg()[0] < workers+12 and shutil.disk_usage(WORK).free > 50_000_000_000):
            return
        time.sleep(20)
    raise RuntimeError("shared server busy")


def run(fresh):
    import fcntl
    n = 10 if fresh else 24
    cap = LARGE if fresh else SMALL
    cores = physical_cores()[-n:]
    if len(cores) < n:
        raise RuntimeError("insufficient cores")
    capacity(n, cap)
    root = WORK/("fresh04" if fresh else "regression04")
    root.mkdir(exist_ok=True)
    guard = (WORK/"active04.lock").open("a+b")
    fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
    panel = cases(fresh)
    if len(panel) != (60 if fresh else 52):
        raise ValueError("incomplete panel")
    meta = dict(tools=trial.tools(), sources=source_ids(), runner=sha(Path(__file__)),
                reference=sha(Path(trial.__file__)), order_seed=SEED, cpus=cores,
                host=platform.release(), python=platform.python_version(), flags=trial.FLAGS,
                check_timeout=trial.CHECK_TIMEOUT, inputs={r["gbd"]: r["sha256"] for _,r in panel})
    if fresh:
        freeze = json.loads((HERE/"freeze.json").read_bytes())
        for key in ("tools", "sources", "runner", "reference"):
            if freeze[key] != meta[key]:
                raise ValueError(f"{key} changed since freeze")
        if freeze["selection"] != sha(HERE/"selection.json"):
            raise ValueError("selection changed")
        meta["freeze"] = sha(HERE/"freeze.json")
    config = root/"meta.json"
    if config.exists() and json.loads(config.read_bytes()) != meta:
        raise ValueError("configuration changed")
    save(config, meta)
    blocks = schedule(panel)
    def lane(i):
        for suite, case, seed, order in blocks[i::n]:
            for engine in order:
                path = root/f"{case['gbd']}-{seed}-{engine}.json"
                if path.exists():
                    continue
                capacity(n, cap)
                item = launch(suite, case, seed, engine, cores[i])
                save(path, item)
                print(suite, case["gbd"][:8], seed, engine, item["status"], item["seconds"], flush=True)
    with ThreadPoolExecutor(n) as pool:
        list(pool.map(lane, range(n)))
    records = [json.loads((root/f"{case['gbd']}-{seed}-{engine}.json").read_bytes())
               for suite, case, seed, order in blocks for engine in order]
    save(root/"results.json", dict(environment=meta, records=records))
    print(Counter((r["suite"],r["engine"],r["status"]) for r in records))


if __name__ == "__main__":
    if sys.argv[1:2] == ["--worker"]:
        suite, gbd, engine, seed, cpu, expected = sys.argv[2:]
        print(json.dumps(run_trial(suite, gbd, engine, int(seed), int(cpu), expected)))
    elif sys.argv[1:] in (["regression"], ["fresh"]):
        run(sys.argv[1] == "fresh")
    else:
        raise SystemExit("use regression or fresh")
