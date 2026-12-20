"""Post hoc controls. Keep the primary solver and its decision rule frozen."""
import json
import os
from pathlib import Path
import re
import subprocess
from time import perf_counter, sleep

from .collect import certify
from .experiment import (OUT, BASEBALL, CADICAL, SOLVE, cases, metadata, replay,
                         sha, source, statistics)


def phases(text):
    """CaDiCaL 3.1.0 prints seconds and percentages for profiled procedures."""
    return {name: float(secs) for secs, name in re.findall(
        r"^c\s+\S+\s+\S+%\s+\S+\s+([0-9.]+)\s+\S+%\s+(lucky|solve|parse)\s*$",
        text, re.M)}


def test(t):
    import resource
    os.sched_setaffinity(0, {t["cpu"]})
    cap = t["memory_mib"] << 20
    resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
    path = OUT / t["id"]
    k, arm = t["case"], t["arm"]
    src = source(k, arm)
    cmd = [CADICAL, *SOLVE, f"--seed={t['seed']}", *t["extra"], "-t", "60",
           "-w", path.with_suffix(".sol"), src]
    if arm not in ("raw", "base"):
        replay(k, metadata(k))
    start = perf_counter()
    with path.with_suffix(".log").open("xb") as out:
        rc = subprocess.run(cmd, stdout=out, stderr=subprocess.STDOUT, timeout=75).returncode
    wall = perf_counter()-start
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    log = path.with_suffix(".log").read_text()
    if rc not in (0, 10) or (rc == 0 and path.with_suffix(".sol").read_bytes().strip() != b"c UNKNOWN"):
        raise ValueError((t["id"], rc))
    return dict(id=t["id"], exit=rc, wall_s=wall, profile=phases(log),
                cpu_s=usage.ru_utime+usage.ru_stime, rss_kib=usage.ru_maxrss,
                log_sha256=sha(path.with_suffix(".log")), **statistics(log))


def plan_for(manifest):
    for t in manifest["plan"]:
        if t["cutoff"] == 60:
            yield {**t, "id": "control-" + t["id"],
                   "extra": ["--no-lucky"] if t["case"] == BASEBALL else ["-c", "250000"]}


def main():
    import multiprocessing as mp
    manifest = json.loads((OUT / "manifest.json").read_bytes())
    raw = json.loads((OUT / "records.json").read_bytes())
    if raw["manifest"] != sha(OUT / "manifest.json") or sha(CADICAL) != manifest["cadical"]:
        raise ValueError("primary experiment changed")
    profiles = {}
    for r in raw["records"]:
        log = OUT / (r["id"] + ".log")
        if sha(log) != r["log_sha256"]:
            raise ValueError("primary log mismatch")
        if r["id"].startswith(BASEBALL):
            profiles[r["id"]] = phases(log.read_text())
    plan = list(plan_for(manifest))
    for k, item in manifest["inputs"].items():
        for arm, info in item["arms"].items():
            if sha(source(k, arm)) != info["input"]:
                raise ValueError("input drift")
    def idle():
        sample = list(map(int, Path("/proc/stat").read_text().splitlines()[0].split()[1:9]))
        return sum(sample), sample[3]
    a, b = idle()
    sleep(3)
    c, d = idle()
    if d-b < .85*(c-a) or int(re.search(
            r"MemAvailable:\s*(\d+)", Path("/proc/meminfo").read_text())[1]) < 175 * 2**20:
        raise RuntimeError("defer while host busy")
    with mp.get_context("fork").Pool(len(plan), maxtasksperchild=1) as pool:
        records = pool.map(test, plan, chunksize=1)
    originals = {r["gbd"][:8]: r for r in cases()}
    for t, r in zip(plan, records):
        if r["exit"] == 10:
            certify(t, r, originals[t["case"]])
    (OUT / "controls.json").write_text(json.dumps(
        dict(primary=sha(OUT / "records.json"), baseball=profiles, records=records),
        indent=1) + "\n")


if __name__ == "__main__":
    main()
