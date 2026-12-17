"""Explore residual solving, with the old Hamiltonian regression as an identity control."""
import argparse
import json
from pathlib import Path
from random import Random
import tempfile

from np.research.neon.support_census import CAP, HERE, REFERENCE, cnf, sha
from np.research.neon.support_residual import trial


def run(study, folder, reducer):
    group = Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    cg = Path("/sys/fs/cgroup") / group
    if not 0 <= CAP - int((cg/"memory.max").read_text()) < 4096 or int((cg/"memory.swap.max").read_text()):
        raise RuntimeError("expected bounded scope")
    def kills():
        return dict(line.split() for line in (cg/"memory.events").read_text().splitlines())["oom_kill"]
    rng = Random(6903)
    report = dict(study=sha(study), solver=sha(REFERENCE/"cadical"), reducer=sha(reducer),
                  driver=sha(__file__), source=sha(HERE/"support_reduce.cpp"),
                  handoff=sha(HERE/"support_residual.py"), cap=CAP, limit=5, records=[])
    for r in json.loads(study.read_bytes())["records"]:
        key = "priority" if "priority" in r else "units"
        units = r.get(key, {}).get("units", 0)
        if not units and r["family"] != "hamiltonian":
            continue
        src = cnf(r["gbd"])
        if sha(src) != r["sha256"]:
            raise ValueError("input mismatch")
        prefix = None
        if units:
            prefix = folder/(r["gbd"]+"-"+key+".lrat")
            if sha(prefix) != r[key]["proof_sha256"] or r[key]["prefix_replay"]["steps"] != units:
                raise ValueError("prefix mismatch")
        for seed in ([0, 2] if not units else [0]):
            record = dict(gbd=r["gbd"], family=r["family"], units=units, seed=seed, mode=key)
            for reduce in rng.sample([False, True], 2):
                name = "residual" if reduce else "original"
                with tempfile.TemporaryDirectory(dir=".") as d:
                    before = kills()
                    try:
                        info = trial(src, prefix if reduce else None, reducer, REFERENCE/"cadical",
                                     REFERENCE/"lrat-check", Path(d), seconds=5, seed=seed)
                    except RuntimeError:
                        if kills() == before:
                            raise
                        info = {}
                    if kills() != before:
                        info["status"] = "OOM"
                    record[name] = info
                    print(r["gbd"][:8], seed, name, info, flush=True)
            report["records"].append(record)
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("study", "folder", "reducer", "output"):
        p.add_argument(arg, type=Path)
    opt = p.parse_args()
    result = run(opt.study, opt.folder, opt.reducer.resolve())
    with opt.output.open("x") as f:
        print(json.dumps(result, indent=2), file=f)
