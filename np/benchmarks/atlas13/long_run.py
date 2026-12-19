"""Frozen Atlas 1.3 long-panel runner. Use one private Linux tree per shard."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import platform
import signal
import subprocess
import sys
import tempfile
import time
from unittest.mock import patch

from np.benchmarks.atlas08 import run as base
from np.benchmarks.atlas08.panel import get
from np.native_sat.build import sha
from .long_panel import HERE, ARMS

MODULE = "np.benchmarks.atlas13.long_run"
ROOT, WORK = base.ROOT, base.WORK
OLD = ROOT / "old"
PLAN = HERE / "long_plan.json"
FREEZE = HERE / "long_freeze.json"
PLAN_HASH = "6394c613a7728e20dbb7ec53c9954c008db5c6774ca799dd1fbf00563af0a06a"
RELEASE = "567bce838f7f7516371b08d3378a0ef5f8a853bd"
CONTROL = "723d0004a32241c3c17b11f4db06fd9f61ce8d98"
SOLVE, CHECK = 300, 600
LIMIT = 12_000_000_000
SEED = 0


def plan():
    if sha(PLAN) != PLAN_HASH:
        raise ValueError("changed preregistration")
    data = json.loads(PLAN.read_bytes())
    if (data["arms"], data["solve_seconds"], data["check_seconds"], data["job_bytes"],
            data["seed"]) != (ARMS, SOLVE, CHECK, LIMIT, SEED):
        raise ValueError("protocol mismatch")
    return data["instances"]


def cases(shard):
    if shard not in (0, 1):
        raise ValueError("bad shard")
    return plan()[shard::2]


def order(gbd):
    return sorted(ARMS, key=lambda a: sha256(f"atlas13-long-v1/{gbd}/{a}".encode()).digest())


def identity():
    plan()
    tools = [*base.route.BINARIES.values(), base.binary("ae"), base.checker(True),
             base.checker(False), base.rewrite.BINARY]
    binaries = {p.name: sha(p) for p in tools}
    ref = HERE.parent / "atlas12/freeze.json"
    known = json.loads(ref.read_bytes())["binaries"]
    for k in ("cadical", "kissat-solver", "ae-solver", "lrat-check", "drat-trim"):
        if known[k] != binaries[k]:
            raise RuntimeError(f"baseline mismatch {k}")
    files = {path.resolve() for m in tuple(sys.modules.values())
             if (f := getattr(m, "__file__", None)) and
             (path := Path(f)).resolve().is_relative_to(ROOT / "np")}
    files.update([PLAN, ref, HERE / "build_long.sh", ROOT / "np/native_sat/rewrite/factor.py",
                  OLD / "np/native_sat/rewrite/run.py", Path(__file__).resolve()])
    for root in (ROOT, OLD):
        for ext in ("*.cpp", "*.hpp"):
            files.update((root / "np/native_sat").rglob(ext))
    return dict(release=RELEASE, control=CONTROL, plan=PLAN_HASH, arms=ARMS,
                seed=SEED, seconds=SOLVE, check_seconds=CHECK, cap_bytes=LIMIT,
                target_lanes=base.WORKERS, order="sha256(atlas13-long-v1/<gbd>/<arm>)",
                python=platform.python_version(),
                gcc=subprocess.check_output(["gcc", "-dumpfullversion"], text=True).strip(),
                binaries=binaries, previous={k: sha(OLD / "bin" / k)
                                           for k in ("atlas-front", "atlas-rewrite")},
                sources={p.relative_to(ROOT).as_posix(): sha(p) for p in sorted(files)},
                dependencies={p.name: sha(p) for p in [
                    WORK / "ae.tar.xz", WORK / "kissat.tar.gz",
                    ROOT / "np/tmp/competition-native/cadical-3.1.0.tar.gz",
                    ROOT / "np/tmp/competition-native/drat-pinned.tar.gz"]})


def frozen():
    if identity() != json.loads(FREEZE.read_bytes()):
        raise RuntimeError("configuration changed since freeze")


def lock(shard):
    frozen()
    with ThreadPoolExecutor(4) as pool:
        rows = list(pool.map(get, cases(shard)))
    data = dict(shard=shard, freeze=sha(FREEZE), plan=PLAN_HASH, instances=rows)
    path = HERE / f"long_inputs{shard}.json"
    if path.exists() and json.loads(path.read_bytes()) != data:
        raise ValueError("lock mismatch")
    base.save(path, data)


def configured(arm):
    if arm not in ARMS:
        raise ValueError(arm)
    controller = base.rewrite
    if arm == "atlas121-cadical":
        spec = importlib.util.spec_from_file_location(
            "np.native_sat.rewrite.control", OLD / "np/native_sat/rewrite/run.py")
        controller = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(controller)
        controller.BINARY = OLD / "bin/atlas-rewrite"
        base.route.BINARIES["front"] = OLD / "bin/atlas-front"
    return controller, ("auto" if "-" in arm else "stock"), arm.split("-")[-1]


def worker(arm, gbd, digest, cpu):
    import resource
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    os.sched_setaffinity(0, {cpu})
    group = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")

    def stat(key):
        return int((group / ("memory." + key)).read_text())

    if not 0 <= LIMIT - stat("max") < os.sysconf("SC_PAGE_SIZE") or stat("swap.max"):
        raise RuntimeError("unbounded job")
    src = base.cnf(gbd)
    if sha(src) != digest:
        raise ValueError("input changed")
    controller, mode, backend = configured(arm)
    # Keep verification failures distinct from backend errors. Cap the
    # streaming model check as well as the two external proof checkers.
    began = None

    def timed(fn):
        def verify(*a, **kw):
            nonlocal began
            began = time.perf_counter()
            return fn(*a, **kw)
        return verify

    def alarm(*_):
        raise TimeoutError("model verification deadline")

    def model(*a, **kw):
        signal.signal(signal.SIGALRM, alarm)
        signal.alarm(CHECK)
        try:
            return base.route.verify_model(*a, **kw)
        finally:
            signal.alarm(0)

    with (tempfile.TemporaryDirectory(dir=WORK) as tmp,
          patch.object(controller, "verify_lrat", timed(controller.verify_lrat)),
          patch.object(controller, "verify_drat", timed(controller.verify_drat)),
          patch.object(controller, "verify_model", timed(model))):
        start = time.perf_counter()
        try:
            row = controller.solve(src, Path(tmp)/"trial", mode, backend,
                                   seconds=SOLVE, seed=SEED, check_seconds=CHECK)
        except (OSError, ValueError, RuntimeError, MemoryError, subprocess.SubprocessError) as err:
            now = time.perf_counter()
            if began is None:
                row = dict(status="ERROR", seconds=now-start)
            else:
                row = dict(status="CHECK_TIMEOUT" if isinstance(err, TimeoutError) else "CHECK_ERROR",
                           seconds=began-start, check_s=now-began)
            row["detail"] = str(err)[-400:].replace(tmp, "<work>")
        events = dict(line.split() for line in (group/"memory.events").read_text().splitlines())
        row.update(peak=stat("peak"), oom=int(events["oom_kill"]),
                   max_rss_bytes=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss*1024)
        if row["oom"]:
            row["status"] = "CHECK_OOM" if began is not None else "OOM"
        elif row.get("check_s", 0) > CHECK:
            row["status"] = "CHECK_TIMEOUT"
        good = row["status"] in ("SAT", "UNSAT")
        if good and (began is None or row["seconds"] > SOLVE or "sha256" not in row):
            raise RuntimeError("uncertified score")
        row["par2"] = row["seconds"] if good else 2*SOLVE
        return row


def invoke(arm, case, cpu):
    cmd = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={LIMIT}",
           "-p", "MemorySwapMax=0", "-p", "OOMPolicy=continue", "--", "nice", "-n", "15",
           sys.executable, "-B", "-m", MODULE, "worker", arm, case["gbd"], case["sha256"], str(cpu)]
    started = datetime.now(timezone.utc).isoformat()
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=SOLVE+CHECK+180)
    if p.returncode:
        raise RuntimeError(p.stderr[-600:])
    row = json.loads(p.stdout)
    if row["status"] in ("SAT", "UNSAT") and row["status"].lower() != case["result"]:
        raise RuntimeError("inconsistent result")
    row.update(engine=arm, gbd=case["gbd"], cpu=cpu, family=case["family"], start=started,
               end=datetime.now(timezone.utc).isoformat())
    return row


def smoke():
    for result, text in [("sat", "1 2 0\n-1 2 0\n"), ("unsat", "1 0\n-1 0\n")]:
        key = "test-" + result
        src = base.cnf(key)
        src.parent.mkdir(exist_ok=True, parents=True)
        src.write_text("p cnf 2 2\n" + text)
        for arm in ARMS:
            row = invoke(arm, dict(gbd=key, sha256=sha(src), family="control", result=result), base.cores()[0])
            if row["status"].lower() != result:
                raise RuntimeError(row)
            print(arm, result, row["certificate"], flush=True)


def launch(shard, locked):
    import fcntl
    frozen()
    guard = (WORK / "active-long.lock").open("a+b")
    fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
    path = HERE / f"long_inputs{shard}.json"
    data = json.loads(path.read_bytes())
    if (sha(path) != locked or data["plan"] != PLAN_HASH or data["freeze"] != sha(FREEZE)
            or data["shard"] != shard or any(any(a[k] != v for k,v in b.items())
            for a,b in zip(data["instances"], cases(shard), strict=True))):
        raise RuntimeError("input panel changed")
    cpus = base.cores()
    if len(cpus) != base.WORKERS:
        raise RuntimeError("insufficient cores")
    root = WORK / f"long-{shard}"
    root.mkdir(exist_ok=True)
    name = next(l.split(":",1)[1].strip() for l in Path("/proc/cpuinfo").read_text().splitlines()
                if l.startswith("model name"))
    meta = dict(shard=shard, freeze=sha(FREEZE), inputs=locked, cpus=cpus, model=name,
                linux=platform.release(), python=platform.python_version())
    if (root/"env.json").exists() and json.loads((root/"env.json").read_bytes()) != meta:
        raise RuntimeError("resumption environment changed")
    base.save(root/"env.json", meta)
    # One input per lane. Its seven non-overlapping trials run in hash order.
    from queue import Queue, Empty
    queue = Queue()
    for c in data["instances"]:
        queue.put(c)

    def lane(cpu):
        while True:
            try:
                case = queue.get_nowait()
            except Empty:
                return
            gbd = case["gbd"]
            for engine in order(gbd):
                target = root / f"{gbd}-{engine}.json"
                if target.exists():
                    continue
                base.capacity()
                row = invoke(engine, case, cpu)
                base.save(target, row)
                print(gbd, engine, row["status"], round(row["seconds"], 4), flush=True)

    with ThreadPoolExecutor(len(cpus)) as pool:
        list(pool.map(lane, cpus))
    rows = [json.loads((root / f"{c['gbd']}-{e}.json").read_bytes())
            for c in data["instances"] for e in order(c["gbd"])]
    base.save(WORK / f"long_results{shard}.json", dict(environment=meta, records=rows))


if __name__ == "__main__":
    op = sys.argv[1]
    if op == "freeze":
        with FREEZE.open("x") as f:
            print(json.dumps(identity(), indent=2), file=f)
    elif op == "worker":
        print(json.dumps(worker(*sys.argv[2:5], int(sys.argv[5]))))
    elif op == "lock":
        lock(int(sys.argv[2]))
    elif op == "smoke":
        smoke()
    elif op == "start":
        launch(int(sys.argv[2]), sys.argv[3])
    else:
        raise ValueError(op)
