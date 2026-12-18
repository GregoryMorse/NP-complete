"""Confirm the same cases using the integrated CDCL solver and original-DIMACS replay."""
import json
import os
from pathlib import Path
import tempfile

from np.benchmarks.blind25 import trial
from np.benchmarks.blind25.data import WORK, cnf, sha
from .diagnostic import CAP, STRUCTURE, environment, inputs


def run():
    group=Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    if not 0 <= CAP-int((group/"memory.max").read_text()) < os.sysconf("SC_PAGE_SIZE"):
        raise ValueError("use an isolated 1.8 GB scope")
    env=environment()
    env.update(flags=trial.FLAGS["atlas"], deadline=5, driver=sha(Path(__file__)))
    cases=inputs()
    records=[]
    for family in STRUCTURE:
        item=cases[family]
        src=cnf(item["gbd"])
        if sha(src)!=item["sha256"]:
            raise ValueError("input drift")
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            row=trial.solve("atlas",src,0,Path(tmp),deadline=5)
            if row["status"] not in (item["result"].upper(),"TIMEOUT"):
                raise RuntimeError(row)
            row.pop("solve_peak_bytes")
            records.append(dict(family=family,gbd=item["gbd"],**row))
    return dict(environment=env,records=records)


if __name__=="__main__":
    print(json.dumps(run(),indent=2))
