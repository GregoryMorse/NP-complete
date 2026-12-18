"""Paired, retired-input stress test. One family at a time per 1.8 GB scope."""
import json
import os
from pathlib import Path
import random
import sys
import tempfile

from np.benchmarks.blind25.data import WORK, cnf
from np.native_sat import route
from np.native_sat.bench import checker
from np.native_sat.build import sha
from np.native_sat.rewrite import run
from .cases import cases, HERE

ARMS = {"cadical": ("stock", "factor", "bva", "sbva", "sym"),
        "kissat": ("stock", "structural", "bva", "sbva", "sym")}
LIMITS = dict(seconds=10, cap_ms=250, check_seconds=120, seed=0)


def sources():
    native = HERE.parents[1]/"native_sat"
    return {f: sha(native/f) for f in ("route.py", "rewrite/run.py", "rewrite/rewrite.cpp",
                                      "rewrite/build.py", "input.hpp", "atlas.hpp")}


def order(case):
    arms = [(b, m) for b in ARMS for m in ARMS[b]]
    random.Random(int(case["gbd"], 16)).shuffle(arms)
    return arms


def worker(job):
    group = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    if not 0 <= 1_800_000_000-int((group/"memory.max").read_text()) < os.sysconf("SC_PAGE_SIZE"):
        raise ValueError("use an isolated 1.8 GB scope")
    position, i = divmod(job, len(cases()))
    case = cases()[i]
    src = cnf(case["gbd"])
    if sha(src) != case["sha256"]:
        raise ValueError("checksum mismatch")
    backend, mode = order(case)[position]
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        row = run.solve(src, Path(tmp)/"trial", mode, backend, **LIMITS)
        if row["status"] not in ("TIMEOUT", "CHECK_TIMEOUT") and row["status"].lower() != case["result"]:
            raise RuntimeError(row)
        print(job, case["family"], backend, mode, row["stage"], row["status"],
              round(row["seconds"], 4), flush=True)
    path = WORK/f"trial06-{job}.json"
    path.write_text(json.dumps(dict(gbd=case["gbd"], **row,
                                    peak=int((group/"memory.peak").read_text()))))


def collect():
    records = []
    for i, case in enumerate(cases()):
        trials = []
        for j, pair in enumerate(order(case)):
            job = j*len(cases())+i
            item = json.loads((WORK/f"trial06-{job}.json").read_bytes())
            if item.pop("gbd") != case["gbd"] or (item["backend"], item["mode"]) != pair:
                raise ValueError("mismatched jobs")
            trials.append(item)
        records.append(dict(family=case["family"], gbd=case["gbd"], trials=trials))
    tools = {b: sha(route.BINARIES[b]) for b in ARMS}
    tools.update(rewrite=sha(run.BINARY), lrat=sha(checker(True)), drat=sha(checker(False)))
    meta = dict(tools=tools, limits=LIMITS, sources=sources(), driver=sha(Path(__file__)),
                selection=sha(HERE/"cases.py"))
    print(json.dumps(dict(environment=meta, records=records), indent=2))


if __name__ == "__main__":
    if sys.argv[1] == "collect":
        collect()
    else:
        worker(int(sys.argv[1]))
