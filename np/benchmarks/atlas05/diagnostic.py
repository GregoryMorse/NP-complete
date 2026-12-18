"""Retired cases only. Separate CaDiCaL interruption from actual inference."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

from np.benchmarks.blind25 import trial
from np.benchmarks.blind25.data import WORK, cnf, fetch, sha
from np.native_sat.build import HERE as NATIVE

HERE = Path(__file__).parent
REFERENCE = HERE.parent/"atlas04"
SWINGS = ("unknown-cases", "random-csp", "maximum-constraint-partition",
          "erdos-discrepancy", "purdom-instances")
STRUCTURE = ("pigeon-hole", "minimal-disagreement-parity", "fpga-routing",
             "random-graph-xorsat", "ordering-principle-xor", "mutilated-chessboard")
CONFIGS = {"plain": ["--plain"], "pause": ["--resume-only"],
           "eager": ["--after=0"], "default": []}
MODULE = "np.benchmarks.atlas05.diagnostic"
CAP = 1_800_000_000


def inputs():
    rows = json.loads((REFERENCE/"inputs.json").read_bytes())["instances"]
    return {r["family"]: r for r in rows if r["family"] in SWINGS+STRUCTURE}


def prepare(item):
    expected = {k:v for k,v in item.items() if k not in ("family","result")}
    fetch(item["gbd"], expected, True)


def environment():
    return dict(tools=trial.tools(), sources={p.name: sha(p) for p in sorted(NATIVE.iterdir())
                if p.suffix in (".hpp",".cpp") or p.name == "build.py"},
                lock=sha(REFERENCE/"inputs.json"), script=sha(Path(__file__)),
                cap=CAP, seed=0, flags=CONFIGS, deadline=105)


def worker(family, cpu):
    os.sched_setaffinity(0, {cpu})
    cg = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    if not 0 <= CAP-int((cg/"memory.max").read_text()) < os.sysconf("SC_PAGE_SIZE"):
        raise ValueError("unbounded job")
    item = inputs()[family]
    src = cnf(item["gbd"])
    if sha(src) != item["sha256"]:
        raise ValueError("wrong input")
    modes = list(CONFIGS)
    random.Random(505+cpu).shuffle(modes)
    for mode in modes:
        trial.FLAGS["atlas"] = [*CONFIGS[mode], "--lrat", "--checkpoint"]
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            row = trial.solve("atlas", src, 0, Path(tmp), deadline=105)
            row.pop("solve_peak_bytes")
            for line in (Path(tmp)/"answer").read_text().splitlines():
                if line.startswith("c checkpoint "):
                    parts = line.split()[2:]
                    row["resume"] = dict(zip(parts[::2], map(int,parts[1::2]),strict=True))
            if row["status"] not in (item["result"].upper(), "TIMEOUT"):
                raise RuntimeError(row)
            print(json.dumps(dict(family=family, gbd=item["gbd"], cpu=cpu, mode=mode, **row)), flush=True)


def run():
    cores = {}
    for cpu in sorted(os.sched_getaffinity(0)):
        siblings = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text()
        cores.setdefault(siblings, cpu)
    mem = {s.split(":")[0]: int(s.split()[1])*1024 for s in Path("/proc/meminfo").read_text().splitlines()
           if s.startswith(("MemTotal:", "MemAvailable:"))}
    if (len(cores)<5 or os.getloadavg()[0] > 12 or mem["MemAvailable"]<mem["MemTotal"]*0.6
            or mem["MemTotal"]<24_000_000_000):
        raise RuntimeError("shared server busy")
    def lane(case):
        family, cpu = case
        args = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={CAP}",
                "-p", "MemorySwapMax=0", "--", "nice", "-n", "15",
                sys.executable, "-B", "-m", MODULE, "--worker", family, str(cpu)]
        return [json.loads(s) for s in subprocess.check_output(args, text=True).splitlines()]
    meta = environment()
    with ThreadPoolExecutor(5) as pool:
        results = list(pool.map(lane, zip(SWINGS, list(cores.values())[-5:], strict=True)))
    return dict(environment=meta, records=[r for block in results for r in block])


if __name__ == "__main__":
    if sys.argv[1:2] == ["--worker"]:
        worker(sys.argv[2], int(sys.argv[3]))
    elif sys.argv[1:] == ["--fetch"]:
        for item in inputs().values():
            prepare(item)
    else:
        print(json.dumps(run(), indent=2))
