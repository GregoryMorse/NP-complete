"""Retired inputs only. Run as a module from the repo root on Linux."""
import argparse
import hashlib
import json
from pathlib import Path
import platform
import resource
import subprocess
import sys
import tempfile
import time

from np.benchmarks.blind25.data import cnf, locked, selection
from np.native_sat.public import MANIFEST
from np.research.neon.support_cdcl import check_prefix

CAP = 1_800_000_000
HERE = Path(__file__).parent
REFERENCE = Path("np/tmp/native-sat-v1")


def sha(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def inputs():
    pilot = json.loads(MANIFEST.read_bytes())["main2025"]
    data = json.loads(Path("np/results/atlas-sat-v02-main2025.json").read_bytes())
    digests = {x["family"].split("/")[1]: x["sha256"] for x in data["records"]}
    for x in pilot:
        yield "main2025", x, digests[x["family"]]
    for x, lock in zip(selection()["instances"], locked(), strict=True):
        yield "blind25", x, lock["sha256"]


def measure(command):
    group = Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    cg = Path("/sys/fs/cgroup") / group
    if not 0 <= CAP - int((cg/"memory.max").read_text()) < 4096 or int((cg/"memory.swap.max").read_text()):
        raise RuntimeError("expected bounded scope")
    if command[0] == "prefix":
        start = time.perf_counter()
        stats = check_prefix(*map(Path, command[1:]))
        return dict(stats, seconds=round(time.perf_counter()-start, 6))
    solver = command[-1] in {"scan", "3", "gate", "auto", "units", "priority", "lift"}
    start = time.perf_counter()
    p = subprocess.run(command, capture_output=True, timeout=30 if solver else 300)
    dt = time.perf_counter() - start
    info = dict(seconds=round(dt, 6), rss=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss * 1024,
                group_peak=int((cg/"memory.peak").read_text()), exit=p.returncode)
    if solver:
        stats = json.loads(p.stdout)
        if p.returncode != (20 if stats["closed"] else 0) or dt > 30:
            raise ValueError(f"search failed {p.stderr[-500:]!r}")
        info.update(stats)
    elif p.returncode or b"c VERIFIED" not in p.stdout.splitlines() or dt > 300:
        raise ValueError(f"replay failed {p.stdout[-500:]!r}")
    return info


def isolated(*cmd):
    args = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={CAP}",
            "-p", "MemorySwapMax=0", "--", "nice", "-n", "15", sys.executable, "-B",
            "-m", "np.research.neon.support_census", "--worker", *map(str, cmd)]
    return json.loads(subprocess.check_output(args, timeout=320))


def run(solver, checker, tmp):
    report = dict(cap=CAP, linux=platform.release(), python=platform.python_version(),
                  prefix_checker=sha(HERE/"support_cdcl.py"),
                  solver=sha(solver), checker=sha(checker), driver=sha(__file__),
                  source=sha(HERE/"support.cpp"), records=[])
    for suite, x, digest in inputs():
        gbd = x["gbd"]
        src, proof = cnf(gbd), tmp / (gbd+".lrat")
        if sha(src) != digest:
            raise ValueError(f"input mismatch {gbd}")
        mode = "scan" if x["family"] == "cryptography-simon" else "3"
        s = isolated(solver, src, proof, mode)
        row = dict(suite=suite, family=x["family"], gbd=gbd, sha256=digest, mode=mode, search=s)
        if s["steps"]:
            row.update(proof_sha256=sha(proof), proof_bytes=proof.stat().st_size)
            if s["closed"]:
                row["replay"] = isolated(checker, src, proof)
            else:
                meta = isolated("prefix", src, proof)
                if any(meta[k] != s[k] for k in ("units", "pairs", "steps", "closed")):
                    raise ValueError(f"mismatched prefix stats {gbd}")
                row["prefix_replay"] = meta
        print(x["family"], gbd[:8], s["rows"], s["edges"], s["units"], s["pairs"],
              s["closed"], s["seconds"], flush=True)
        report["records"].append(row)
    return report


if __name__ == "__main__":
    if sys.argv[1:2] == ["--worker"]:
        print(json.dumps(measure(sys.argv[2:])))
    else:
        p = argparse.ArgumentParser(description=__doc__)
        p.add_argument("solver", type=Path)
        p.add_argument("output", type=Path)
        p.add_argument("--checker", type=Path, default=REFERENCE/"lrat-check")
        p.add_argument("--keep", type=Path, help="new directory for prefixes and proofs")
        opt = p.parse_args()
        if opt.keep:
            opt.keep.mkdir()
            result = run(opt.solver.resolve(), opt.checker, opt.keep)
        else:
            with tempfile.TemporaryDirectory(dir=".") as name:
                result = run(opt.solver.resolve(), opt.checker, Path(name))
        with opt.output.open("x") as f:
            print(json.dumps(result, indent=2), file=f)
