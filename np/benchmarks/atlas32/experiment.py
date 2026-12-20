"""Frozen, paired offline test of the RR176 conclusions. Run in a fresh Linux workspace."""
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
from time import perf_counter

from np.benchmarks.atlas31.after import CADICAL, FLAGS, sha
from np.benchmarks.atlas31.cases import HERE, cases, fetch, verified
from np.benchmarks.atlas31.replay import load, replay

OUT = Path("paired")
BASEBALL, CELLULAR, CYCLE = "792b33e1", "cd361d33", "7f3b4902"
ARMS = {
    BASEBALL: ("base", "replay", "units"),
    CELLULAR: ("raw", "base", "replay", "units", "full"),
    CYCLE: ("raw", "base", "replay", "full"),
}
SEEDS = range(4)
LIMITS = (60, 300)
SOLVE = ["--no-colors", "--modelalllits"]
GATE = ("Per case and treatment, require at least two verified wins and zero losses at "
        "300 s against each of base, replay and raw (where distinct), no net loss at "
        "60 s and retention of the long wins after charging offline preparation.")
META = json.loads((HERE / "units.json").read_bytes())


def metadata(k):
    if k == BASEBALL:
        return META["raw"]
    record, = (r for h, r in META["residuals"].items() if h.startswith(k))
    return record


def targets(k, arm):
    rows = metadata(k)["targets"]
    if arm == "units":
        return [r for r in rows if len(r) == 1]
    if arm == "full":
        return rows
    return []


def bind(k, src):
    """Match the signed multiset of every cited premise at its actual DIMACS ID."""
    meta = metadata(k)
    if sha(src) != meta["input"]:
        raise ValueError(f"{k} premise database drift")
    rows = {int(i): r for i, r in json.loads(load(k, meta, "rows")).items()}
    with src.open("rb") as f:
        p, cnf, n, m = f.readline().split()
        if (p, cnf, int(m)) != (b"p", b"cnf", meta["clauses"]):
            raise ValueError("header mismatch")
        for i, line in enumerate(f, 1):
            if i in rows:
                *lits, zero = map(int, line.split())
                if zero or sorted(lits) != sorted(rows.pop(i)):
                    raise ValueError((k, i, "premise mismatch"))
        if i != int(m) or rows:
            raise ValueError("unexpected DIMACS layout")
    replay(k, meta)


def append(src, dst, rows):
    with src.open("rb") as f, dst.open("xb") as out:
        _, _, n, m = f.readline().split()
        out.write(f"p cnf {int(n)} {int(m)+len(rows)}\n".encode())
        shutil.copyfileobj(f, out)
        f.seek(-1, 2)
        if f.read(1) != b"\n":
            out.write(b"\n")
        for row in rows:
            out.write((" ".join(map(str, row)) + " 0\n").encode())


def prepare(r):
    k = r["gbd"][:8]
    if r["result"] != "sat":
        raise ValueError(k)
    try:
        raw = verified(r)
    except FileNotFoundError:
        fetch(r)
        raw = verified(r)
    src, ext, prep = raw, None, 0
    if k != BASEBALL:
        src, ext = OUT / (k + ".cnf"), OUT / (k + ".ext")
        start = perf_counter()
        subprocess.run([CADICAL, *FLAGS, "-o", src, "-e", ext, raw],
                       check=True, capture_output=True, timeout=180)
        prep = perf_counter() - start
    start = perf_counter()
    bind(k, src)
    audit = perf_counter() - start
    arms = {}
    for arm in ARMS[k]:
        rows = targets(k, arm)
        path, elapsed = (raw if arm == "raw" else src), 0
        if rows:
            path = OUT / f"{k}-{arm}.cnf"
            start = perf_counter()
            append(src, path, rows)
            elapsed = perf_counter() - start
        arms[arm] = dict(input=sha(path), units=sum(len(c) == 1 for c in rows),
                         binaries=sum(len(c) == 2 for c in rows), append_s=elapsed)
    return dict(gbd=r["gbd"], family=r["family"], raw=r["sha256"],
                extension=sha(ext) if ext else None, preprocess_s=prep,
                audit_s=audit, prefix=metadata(k)["prefix_sha256"], arms=arms)


def source(k, arm):
    if arm == "raw" or (k == BASEBALL and arm in ("base", "replay")):
        from np.benchmarks.atlas31.cases import cnf
        r, = (r for r in cases() if r["gbd"].startswith(k))
        return cnf(r)
    suffix = "-" + arm if targets(k, arm) else ""
    return OUT / f"{k}{suffix}.cnf"


def schedule(cpus):
    rng = random.Random(3176)
    for seconds in LIMITS:
        blocks = [(k, seed) for seed in SEEDS for k in ARMS]
        rng.shuffle(blocks)
        slots = [list(c) for c in cpus]
        for c in slots:
            rng.shuffle(c)
        for k, seed in blocks:
            arms = list(ARMS[k])
            rng.shuffle(arms)
            # Each case/seed stays on one socket. Swap sockets in wave two.
            socket = (seed + LIMITS.index(seconds)) % 2
            for arm in arms:
                yield dict(id=f"{k}-{seed}-{seconds}-{arm}", case=k, seed=seed,
                           arm=arm, cutoff=seconds, cpu=slots[socket].pop(),
                           memory_mib=3800 if k == BASEBALL else 1664)


def statistics(log):
    stats = {}
    for name in ("conflicts", "decisions", "propagations"):
        match = re.search(r"^c " + name + r":\s+(\d+)", log, re.M)
        stats[name] = int(match[1]) if match else None
    return stats


def trial(t):
    import resource
    os.sched_setaffinity(0, {t["cpu"]})
    cap = t["memory_mib"] << 20
    resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
    path = OUT / t["id"]
    k, arm = t["case"], t["arm"]
    src = source(k, arm)
    seconds = t["cutoff"]
    cmd = [CADICAL, *SOLVE, f"--seed={t['seed']}", "-t", str(seconds),
           "-w", path.with_suffix(".sol"), src]
    with path.with_suffix(".log").open("xb") as out:
        start = perf_counter()
        if arm not in ("raw", "base"):
            replay(k, metadata(k))
        ready = perf_counter()
        try:
            rc = subprocess.run(cmd, stdout=out, stderr=subprocess.STDOUT,
                                timeout=seconds + 15).returncode
        except subprocess.TimeoutExpired:
            rc = -999
        elapsed = perf_counter() - ready
    log = path.with_suffix(".log").read_text(errors="replace")
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    stats = statistics(log)
    if rc not in (0, 10) or (rc == 0 and (path.with_suffix(".sol").read_bytes().strip() != b"c UNKNOWN" or elapsed < seconds - .1)):
        raise RuntimeError((t["id"], rc, log[-500:]))
    record = dict(id=t["id"], exit=rc, wall_s=elapsed, replay_s=ready-start,
                  cpu_s=usage.ru_utime+usage.ru_stime, rss_kib=usage.ru_maxrss,
                  log_sha256=sha(path.with_suffix(".log")), **stats)
    path.with_suffix(".json").write_text(json.dumps(record))


def resources():
    info = Path("/proc/meminfo").read_text()
    total, available = [int(re.search(key + r":\s*(\d+)", info)[1]) / 2**20
                        for key in ("MemTotal", "MemAvailable")]
    load1 = os.getloadavg()[0]
    print(f"{available:.1f}/{total:.1f} GiB available, load {load1}", flush=True)
    if total < 232 or available < 175 or load1 > 16:
        raise RuntimeError("defer until host has capacity")


def main():
    import multiprocessing as mp
    resources()
    cores = [{}, {}]
    for line in subprocess.check_output(["lscpu", "-p=CPU,CORE,SOCKET"], text=True).splitlines():
        if line.startswith("#"):
            continue
        cpu, core, socket = map(int, line.split(","))
        if cpu in os.sched_getaffinity(0):
            cores[socket].setdefault(core, cpu)
    plan = list(schedule([c.values() for c in cores]))
    OUT.mkdir()
    inputs = {r["gbd"][:8]: prepare(r) for r in cases() if r["gbd"][:8] in ARMS}
    manifest = OUT / "manifest.json"
    manifest.write_text(json.dumps(dict(gate=GATE, cadical=sha(CADICAL), solve=SOLVE,
                                        preprocess=FLAGS, inputs=inputs, plan=plan,
                                        runner=sha(Path(__file__))), indent=1) + "\n")
    print("locked", sha(manifest), flush=True)
    ctx = mp.get_context("fork")
    for limit in LIMITS:
        if limit != LIMITS[0]:
            # Load averages retain the first wave. Check actual CPU use before restarting.
            from time import sleep
            def snapshot():
                fields = list(map(int, Path("/proc/stat").read_text().splitlines()[0].split()[1:9]))
                return sum(fields), fields[3]
            t, idle = snapshot()
            sleep(2)
            u, end = snapshot()
            if end - idle < .85 * (u - t) or int(re.search(
                    r"MemAvailable:\s*(\d+)", Path("/proc/meminfo").read_text())[1]) < 175 * 2**20:
                raise RuntimeError("host busy")
        wave = [ctx.Process(target=trial, args=(t,)) for t in plan if t["cutoff"] == limit]
        for worker in wave:
            worker.start()
        for worker in wave:
            worker.join()
        if any(worker.exitcode for worker in wave):
            raise RuntimeError("trial failed")
        print("finished", limit, flush=True)


if __name__ == "__main__":
    main()
