"""Post-selection controls for the three detected families. One process per job."""
import json
import lzma
import os
from pathlib import Path
import random
import shutil
import sys
import tempfile

from np.benchmarks.atlas06.cases import cases
from np.benchmarks.blind25.data import WORK, cnf
from np.native_sat.bench import checker
from np.native_sat.build import sha
from np.native_sat.rewrite import run
from np.native_sat.route import BINARIES

HERE = Path(__file__).resolve().parent
TARGETS = ("fpga-routing", "pigeon-hole", "relativized-pigeon-hole")
MODES = ("stock", "sym", "lex", "relabel", "chain")
BACKENDS = ("cadical", "kissat")
LIMITS = dict(seconds=10, cap_ms=5000, check_seconds=120)
JOBS = [(f,b,m,s) for s in range(3) for f in TARGETS for b in BACKENDS for m in MODES]
random.Random(710).shuffle(JOBS)


def worker(job, folder):
    group = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    if not 0 <= 1_800_000_000-int((group/"memory.max").read_text()) < os.sysconf("SC_PAGE_SIZE"):
        raise ValueError("use an isolated 1.8 GB scope")
    family, backend, mode, seed = JOBS[job]
    case = next(c for c in cases() if c["family"] == family)
    src = cnf(case["gbd"])
    if sha(src) != case["sha256"]:
        raise ValueError("input changed")
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        dest = Path(tmp)/"trial"
        row = run.solve(src, dest, mode, backend, seed=seed, **LIMITS)
        if row["status"] not in ("TIMEOUT", "CHECK_TIMEOUT", "UNSAT"):
            raise RuntimeError(row)
        row.update(peak=int((group/"memory.peak").read_text()), seed=seed, family=family, gbd=case["gbd"])
        if row["stage"] == "applied":
            root = dest/"work"
            row.update(cnf_sha256=sha(root/"rewrite.cnf"))
            if mode != "sym":
                rows = (root/"blocks").read_text().splitlines()
                row.update(k=len(rows), r=len(rows[0].split())-1, blocks_sha256=sha(root/"blocks"))
        if mode == "chain" and backend == "cadical" and seed == 0 and row["status"] == "UNSAT":
            path = folder/(family+".lrat.xz")
            with (dest/"proof").open("rb") as f, lzma.open(path, "xb", preset=3) as out:
                shutil.copyfileobj(f, out)
            row.update(archive=path.name, digest=sha(path), compressed=path.stat().st_size)
        print(job, family, backend, mode, seed, row["status"], round(row["seconds"], 4), flush=True)
        (folder/f"{job}.json").write_text(json.dumps(row))


def collect(folder):
    native = HERE.parents[1]/"native_sat"
    sources = {f: sha(native/f) for f in ("route.py", "rewrite/run.py", "rewrite/rewrite.cpp",
                                          "rewrite/lex.hpp", "rewrite/build.py", "input.hpp", "atlas.hpp")}
    tools = {b: sha(BINARIES[b]) for b in BACKENDS}
    tools.update(rewrite=sha(run.BINARY), lrat=sha(checker(True)), drat=sha(checker(False)))
    meta = dict(tools=tools, limits=LIMITS, sources=sources, driver=sha(Path(__file__)),
                census=sha(HERE/"census.py"))
    rows = []
    for job, spec in enumerate(JOBS):
        row = json.loads((folder/f"{job}.json").read_bytes())
        if tuple(row[k] for k in ("family","backend","mode","seed")) != spec:
            raise ValueError("job mismatch")
        rows.append(row)
    print(json.dumps(dict(environment=meta, records=rows), indent=2))


if __name__ == "__main__":
    directory = Path(sys.argv[2])
    if sys.argv[1] == "collect":
        collect(directory)
    else:
        worker(int(sys.argv[1]), directory)
