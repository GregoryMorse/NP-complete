"""Retired proof format and memory controls. No scores are promoted to the panel."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

from np.benchmarks.atlas13.long_run import HERE, base, LIMIT, SOLVE, CHECK
from np.native_sat.build import sha

MODULE = "np.benchmarks.atlas20.probes"
ROOT = Path("diagnostics")
SMALL, BIG = "08455b2e", "5a72cb58"
CASES = {c["gbd"][:8]: c for i in [0, 1]
         for c in json.loads((HERE / f"long_inputs{i}.json").read_bytes())["instances"]}
BIN = {**base.route.BINARIES, "ae": base.binary("ae"), "drat": base.checker(False),
       "lrat": base.checker(True)}
SOLVERS = [(SMALL, "ae"), (SMALL, "kissat"), (BIG, "ae"), (BIG, "cadical-lrat"),
           (BIG, "cadical-drat"), (BIG, "cadical-none"), (SMALL, "cadical-lrat"),
           (SMALL, "cadical-none")]


TUNING = {"cadical-lrat-bin-control-drop": [],
          "cadical-lrat-bin-tight-drop": ["--reduceint=5"],
          "cadical-lrat-bin-noelim-drop": ["--elim=false"],
          "cadical-lrat-bin-noarena-drop": ["--arena=false"],
          "cadical-lrat-bin-combined-drop": ["--reduceint=5", "--elim=false", "--arena=false"]}


def budget(mode):
    return 20_000_000_000 if mode.endswith("-20") else LIMIT


def command(key, mode, check):
    src = base.cnf(CASES[key]["gbd"])
    proof = ROOT / f"{key}-{mode}.proof"
    binary = "-bin" in mode
    flags = TUNING.get(mode, [])
    mode = mode.split("-bin")[0].removesuffix("-20")
    if check:
        lr = mode == "cadical-lrat"
        if mode == "cadical-none" or (lr and check != "default"):
            raise ValueError(mode)
        tool = BIN["lrat" if lr else "drat"]
        if lr and binary:
            proof = proof.with_suffix(".lrat")
        return [tool, src, proof] + (["-i"] if binary and not lr else []) + (["-f"] if check == "forward" else [])
    if proof.exists():
        raise FileExistsError(proof)
    if mode.startswith("cadical"):
        args = [BIN["cadical"], "-q", "--no-binary", "--modelalllits"]
        if mode == "cadical-lrat":
            args.append("--lrat")
    else:
        args = [BIN[mode], "--no-binary"]
    if binary:
        args.remove("--no-binary")
    return args + flags + ["--seed=0", src] + ([] if mode == "cadical-none" else [proof])


def trial(key, mode, check, cpu):
    os.sched_setaffinity(0, {cpu})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    group = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    def stat(k):
        return int((group / ("memory." + k)).read_text())
    if not 0 <= budget(mode)-stat("max") < os.sysconf("SC_PAGE_SIZE") or stat("swap.max"):
        raise RuntimeError("uncapped job")
    cmd = command(key, mode, check)
    log = ROOT / f"{key}-{mode}-{check or 'solve'}.log"
    samples = []
    advised = 0
    advice_s = 0.
    block = 64 << 20
    dropping = not check and mode.endswith("-drop")
    timeout = CHECK if check else SOLVE
    with log.open("xb") as out:
        start = time.monotonic()
        p = subprocess.Popen(cmd, stdout=out, stderr=subprocess.STDOUT)
        deadline = start + timeout
        expired = False
        while p.poll() is None:
            now = time.monotonic()
            if now >= deadline:
                p.kill()
                p.wait()
                expired = True
                break
            if now-start >= len(samples)*10:
                m = dict(line.split() for line in (group/"memory.stat").read_text().splitlines())
                samples.append([round(now-start, 3), int(m["anon"]), int(m["file"])])
            if dropping and Path(cmd[-1]).exists():
                # Sync the solver's own completed blocks only. Keep the last
                # open block out of the advice range. Charge time to solving.
                end = Path(cmd[-1]).stat().st_size // block * block
                if end > advised:
                    before = time.monotonic()
                    with open(cmd[-1], "r+b", buffering=0) as proof:
                        os.fdatasync(proof.fileno())
                        os.posix_fadvise(proof.fileno(), advised, end-advised, os.POSIX_FADV_DONTNEED)
                    advised = end
                    advice_s += time.monotonic()-before
            try:
                p.wait(timeout=min(1., deadline-now))
            except subprocess.TimeoutExpired:
                continue
        elapsed = time.monotonic() - start
    events = dict(line.split() for line in (group/"memory.events").read_text().splitlines())
    peak = stat("peak")
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss * 1024
    lines = log.read_bytes().splitlines()
    if int(events["oom_kill"]):
        status = "OOM"
    elif expired or elapsed > timeout:
        status = "TIMEOUT"
    elif check:
        expected = b"c VERIFIED" if mode.startswith("cadical-lrat") else b"s VERIFIED"
        status = "VERIFIED" if p.returncode == 0 and expected in lines else "CHECK_ERROR"
    else:
        status = "UNSAT_REPORTED" if p.returncode == 20 and b"s UNSATISFIABLE" in lines else "ERROR"
    result = dict(key=key, mode=mode, action=check or "solve", cpu=cpu, seconds=elapsed,
                  status=status, code=p.returncode, peak=peak, rss=rss, samples=samples)
    if dropping:
        result.update(advised=advised, advice_s=advice_s)
    if not check and not mode.startswith("cadical-none") and Path(cmd[-1]).exists():
        result["bytes"] = Path(cmd[-1]).stat().st_size
    if check:
        result["last_lines"] = [s.decode("ascii","replace")[-140:] for s in lines[-4:]]
    return result


def launch(item):
    key, mode, check, cpu = item
    name = ROOT / f"{key}-{mode}-{check or 'solve'}.json"
    if name.exists():
        return json.loads(name.read_bytes())
    base.capacity()
    cmd = ["systemd-run","--user","--scope","-q","-p",f"MemoryMax={budget(mode)}",
           "-p","MemorySwapMax=0","-p","OOMPolicy=continue","--","nice","-n","15",
           sys.executable,"-B","-m",MODULE,"worker",key,mode,check,str(cpu)]
    record = json.loads(subprocess.check_output(cmd, timeout=CHECK+100))
    base.save(name, record)
    print(name, record["status"], round(record["seconds"], 3), record["rss"], flush=True)
    return record


def binary_probe(drat_only=False):
    """Private clean directory. At most ten concurrent 12 GB scopes."""
    ROOT.mkdir(exist_ok=True)
    freeze = json.loads((HERE/"long_freeze.json").read_bytes())
    for name in ("cadical","ae","kissat","drat","lrat"):
        if sha(BIN[name]) != freeze["binaries"][BIN[name].name]:
            raise RuntimeError(name)
    for k in (SMALL, BIG):
        if sha(base.cnf(CASES[k]["gbd"])) != CASES[k]["sha256"]:
            raise RuntimeError(k)
    total = int(Path("/proc/meminfo").read_text().split("MemTotal:")[1].split()[0])*1024
    if 2*(10*LIMIT+2_000_000_000) > total:
        raise RuntimeError("aggregate cap exceeds half host")
    jobs = [(SMALL,"ae-bin"), (SMALL,"kissat-bin"), (BIG,"ae-bin"),
            (BIG,"ae-bin-drop"), (SMALL,"cadical-lrat-bin"),
            (BIG,"cadical-lrat-bin"), (BIG,"cadical-lrat-bin-drop")]
    if drat_only:
        jobs = jobs[:4]
    def run(job):
        i, (key, mode) = job
        r = launch((key, mode, "", 44+i))
        if r["status"] != "UNSAT_REPORTED":
            return
        path = ROOT/f"{key}-{mode}.proof"
        with path.open("rb") as f:
            if f.read(1) not in (b"a", b"d"):
                raise RuntimeError("expected binary proof")
        if mode.startswith("cadical"):
            return  # independent decoding and LRAT replay in the audit step
        checks = [(key, mode, "default", 44+i)]
        if i < 3:
            checks.append((key,mode,"forward",51+i))
        with ThreadPoolExecutor(2) as pool:
            list(pool.map(launch, checks))
    with ThreadPoolExecutor(len(jobs)) as pool:
        list(pool.map(run, enumerate(jobs)))


def headroom():
    """Relax only memory on the failed large case. Keep the 300s/600s limits."""
    if sha(BIN["cadical"]) != json.loads((HERE/"long_freeze.json").read_bytes())["binaries"]["cadical"]:
        raise RuntimeError("binary mismatch")
    if sha(base.cnf(CASES[BIG]["gbd"])) != CASES[BIG]["sha256"]:
        raise RuntimeError(BIG)
    def run(mode):
        cpu = 54 + int(mode == "cadical-none-20")
        result = launch((BIG, mode, "", cpu))
        if mode == "cadical-lrat-20" and result["status"] == "UNSAT_REPORTED":
            launch((BIG, mode, "default", cpu))
    with ThreadPoolExecutor(2) as pool:
        list(pool.map(run, ("cadical-lrat-20", "cadical-none-20")))


def probe():
    ROOT.mkdir(exist_ok=True)
    freeze = json.loads((HERE/"long_freeze.json").read_bytes())
    for name in ("cadical","ae","kissat","drat","lrat"):
        if sha(BIN[name]) != freeze["binaries"][BIN[name].name]:
            raise RuntimeError(name)
    for k in (SMALL, BIG):
        if sha(base.cnf(CASES[k]["gbd"])) != CASES[k]["sha256"]:
            raise RuntimeError(k)
    with ThreadPoolExecutor(8) as pool:
        def run(job):
            i, (key, mode) = job
            answer = launch((key, mode, "", 44+i))
            if answer["status"] != "UNSAT_REPORTED" or mode == "cadical-none":
                return
            if mode in ("kissat","ae"):
                launch((key,mode,"forward",44+i))
            elif mode == "cadical-lrat":
                launch((key,mode,"default",44+i))
        list(pool.map(run, enumerate(SOLVERS)))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "worker":
        print(json.dumps(trial(*sys.argv[2:5],int(sys.argv[5]))))
    elif sys.argv[1:] == ["binary"]:
        binary_probe()
    elif sys.argv[1:] == ["headroom"]:
        headroom()
    else:
        probe()
