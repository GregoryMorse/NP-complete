"""Confirm the targeted cases after scoring. Never modify frozen evaluation records."""
import json
import lzma
import os
from pathlib import Path
import tempfile

from np.native_sat import route
from np.native_sat.build import sha
from np.benchmarks.blind25.data import WORK, cnf
from .diagnostic import STRUCTURE, environment, inputs

HERE = Path(__file__).parent


def run(folder):
    folder.mkdir()
    meta = environment()
    meta.pop("flags")
    meta.pop("deadline")
    meta.update(route=sha(Path(route.__file__)), front=sha(route.FRONT),
                driver=sha(Path(__file__)))
    cases = inputs()
    records = []
    for family in STRUCTURE:
        item = cases[family]
        src = cnf(item["gbd"])
        if sha(src) != item["sha256"]:
            raise ValueError(f"{family} changed")
        for backend in ("none","cadical","kissat"):
            budget = 5000 if backend == "none" else 100
            for i in range(3 if backend=="none" else 1):
                with tempfile.TemporaryDirectory(dir=WORK) as tmp:
                    dest=Path(tmp)/"candidate"
                    r = route.solve(src,dest,backend=backend,front_ms=budget,seconds=5)
                    if r["status"].lower()!=item["result"] and r["status"]!="TIMEOUT":
                        raise RuntimeError(r)
                    if backend=="none" and i==0 and r["status"] in ("SAT","UNSAT"):
                        trace = r["status"]=="UNSAT"
                        output = dest/"front"/("proof" if trace else "answer")
                        if trace:
                            data = output.read_bytes()
                            suffix = "lrat.xz"
                        else:
                            data = b"".join(s for s in output.read_bytes().splitlines(True)
                                           if s.startswith((b"s ",b"v ")))
                            suffix = "model.xz"
                        path=folder/(family+"."+suffix)
                        path.write_bytes(lzma.compress(data,preset=5))
                        r.update(archive=path.name, digest=sha(path))
                    records.append(dict(family=family,gbd=item["gbd"],trial=i,
                                        backend=backend,front_ms=budget,**r))
                    print(family, backend, i, r["status"], round(r["seconds"],5), flush=True)
    (folder/"targeted.json").write_text(json.dumps(dict(environment=meta,records=records),indent=2)+"\n")


if __name__=="__main__":
    group=Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    if not 0 <= 1_800_000_000-int((group/"memory.max").read_text()) < os.sysconf("SC_PAGE_SIZE"):
        raise ValueError("use an isolated 1.8 GB scope")
    run(WORK/"targeted05")
