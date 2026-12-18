"""Paired one-process-per-instance comparison with mandatory independent checking."""
import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
import hashlib
import io
import json
import math
import os
from pathlib import Path
import platform
import random
import subprocess
from tempfile import TemporaryDirectory
import time

from np.competitive_sat import verify_drat
from np.optimality.memory import limit_memory, peak_memory
from .build import CADICAL, CHECKER, EXE, HERE, WORK, sha
from .public import MANIFEST, cases

FLAGS = {"cadical": ["-q", "--no-binary", "--modelalllits"], "plain": ["--plain"], "atlas": [],
         "guide": ["--guide"], "guided-no-hall": ["--guide", "--no-hall"],
         "phase": ["--phase"], "no-graph": ["--no-graph"], "no-affine": ["--no-affine"], "no-guide": ["--no-guide"], "no-hall": ["--no-hall"]}


def executable(engine):
    return WORK / (("cadical" if engine == "cadical" else "atlas-sat") + EXE)


def verify_model(data, lines):
    """Stream original DIMACS. Never accept a missing, repeated or out-of-range bit."""
    src = data if hasattr(data, "read") else io.BytesIO(data)
    head = []
    for line in src:
        head = line.split()
        if head and head[0] != b"c":
            break
    if head[:2] != [b"p", b"cnf"] or len(head) != 4:
        raise ValueError("invalid input header")
    n, count = map(int, head[2:])
    assignment = bytearray(n + 1)
    done = False
    for line in lines:
        if line == "v":
            continue
        if not line.startswith("v "):
            continue
        if done:
            raise ValueError("extra model lines")
        for value in map(int, line.split()[1:]):
            if done or abs(value) > n or assignment[abs(value)]:
                raise ValueError("invalid model literal")
            if value:
                assignment[abs(value)] = 1 if value > 0 else 2
            else:
                done = True
    if not done or assignment.count(0) != 1:
        raise ValueError("incomplete model")
    good = pending = False
    for line in src:
        words = line.split()
        if not words or words[0] == b"c":
            continue
        if words[0] == b"%":
            break
        for l in map(int, words):
            if l:
                pending = True
                good |= assignment[abs(l)] == (1 if l > 0 else 2)
            else:
                if not good:
                    raise ValueError("falsified input clause")
                count -= 1
                pending = good = False
    if count or pending:
        raise ValueError("invalid input clauses")


def checker(lrat):
    return WORK / (("lrat-check" if lrat else "drat-trim") + EXE)


def verify_lrat(src, proof, timeout=180):
    result = subprocess.run([checker(True), src, proof], timeout=timeout, capture_output=True)
    if result.returncode or b"c VERIFIED" not in result.stdout.splitlines():
        raise ValueError(f"LRAT replay failed: {result.stdout[-480:]!r} {result.stderr[-240:]!r}")


def run(engine, src, data, proof, timeout, seed, *, lrat=False):
    mode = ["--lrat"] if lrat else []
    command = [executable(engine), *FLAGS[engine], *mode, "--seed=" + str(seed), src, proof]
    start = time.perf_counter()
    try:
        proc = subprocess.run(command, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return dict(status="TIMEOUT", seconds=round(time.perf_counter()-start, 6), par2=2*timeout)
    elapsed = round(time.perf_counter()-start, 6)
    if elapsed > timeout:
        return dict(status="TIMEOUT", seconds=elapsed, par2=2*timeout)
    lines = proc.stdout.decode("utf-8", errors="replace").splitlines()
    status = {10: "SATISFIABLE", 20: "UNSATISFIABLE", 0: "UNKNOWN"}.get(proc.returncode)
    if status is None or [s for s in lines if s.startswith("s ")] != ["s "+status]:
        raise RuntimeError(f"{engine} failed ({proc.returncode}): {proc.stderr[:500]!r}")
    row = dict(status=status, seconds=elapsed, par2=2*timeout if not proc.returncode else elapsed)
    for line in lines:
        if line.startswith("c path "):
            fields = line.split()[1:]
            row["stats"] = {k: (v if k == "path" else int(v)) for k,v in zip(fields[::2],fields[1::2],strict=True)}
    start = time.perf_counter()
    if proc.returncode == 10:
        verify_model(data, lines)
    elif proc.returncode == 20:
        if any(s.startswith("v ") for s in lines):
            raise ValueError("unexpected UNSAT witness")
        if lrat:
            verify_lrat(src, proof, timeout=max(180, 5*timeout))
        else:
            verify_drat(checker(False), src, proof, timeout=max(30, 5*timeout))
        row["proof_bytes"] = proof.stat().st_size
    else:
        return row
    row["check_seconds"] = round(time.perf_counter()-start, 6)
    if proc.returncode == 20:
        row["proof_sha256"] = sha(proof)
    return row


def summary(records):
    metrics = defaultdict(Counter)
    for case in records:
        for engine, row in case["runs"].items():
            for family in {case["family"], case["family"].split("/")[0]}:
                s = metrics[family,engine]
                s[row["status"]] += 1
                s["par2"] += row["par2"]
                s["verified"] += int("check_seconds" in row)
    return {f"{family}/{name}": {**s,"par2":round(s["par2"],6)}
            for (family,name),s in sorted(metrics.items())}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite", choices=["all","satlib","main2025"], default="satlib")
    parser.add_argument("--engines", nargs="+", choices=list(FLAGS), default=["cadical","plain","atlas"])
    parser.add_argument("--only", help="substring of family/name")
    parser.add_argument("--timeout", type=float, default=2)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--lrat", action="store_true", help="request and replay text LRAT for every engine")
    parser.add_argument("--out", type=Path, required=True)
    opt = parser.parse_args()
    if not math.isfinite(opt.timeout) or opt.timeout <= 0 or not 0 <= opt.seed <= 2000000000:
        parser.error("invalid limits")
    if len(set(opt.engines)) != len(opt.engines):
        parser.error("duplicate engine")
    memory = limit_memory(1800)
    records = []
    rng = random.Random(opt.seed)
    binary = {path.name: sha(path) for path in [executable(e) for e in opt.engines]+[checker(opt.lrat)]}
    sources = {p.name: sha(p) for p in sorted(HERE.iterdir()) if p.suffix in (".hpp",".cpp",".py",".json")}
    report = dict(suite=opt.suite, proof_format="LRAT" if opt.lrat else "DRAT", only=opt.only, timeout=opt.timeout, seed=opt.seed, engines=opt.engines,
                  host=platform.platform(), cpu=platform.processor(), python=platform.python_version(),
                  processors=os.cpu_count(), memory=memory, start=datetime.now(timezone.utc).isoformat(),
                  cadical=CADICAL, checker=CHECKER, sha256=binary, sources=sources,
                  manifest=sha(MANIFEST), records=records)
    opt.out.parent.mkdir(parents=True,exist_ok=True)
    for family,name,data in cases(opt.suite):
        if opt.only and opt.only not in family+"/"+name:
            continue
        runs = {}
        order = opt.engines.copy()
        rng.shuffle(order)
        with TemporaryDirectory(dir=WORK) as tmp:
            src = Path(tmp)/"input.cnf"
            src.write_bytes(data)
            for engine in order:
                proof = Path(tmp)/(engine + (".lrat" if opt.lrat else ".drat"))
                try:
                    runs[engine] = run(engine,src,data,proof,opt.timeout,opt.seed,lrat=opt.lrat)
                except Exception as exc:
                    raise RuntimeError(f"failed check for {family}/{name} ({engine})") from exc
                proof.unlink(missing_ok=True)
                if sha(executable(engine)) != binary[executable(engine).name]:
                    raise RuntimeError("solver changed during benchmark")
        if len({r["status"] for r in runs.values() if "check_seconds" in r}) > 1:
            raise RuntimeError(f"disagreement on {name}")
        records.append(dict(family=family, name=name, sha256=hashlib.sha256(data).hexdigest(), runs=runs))
        if len(records)%20 == 0 or family.startswith("main2025/"):
            print(len(records),family,name,{e:r["status"] for e,r in runs.items()}, flush=True)
    if not records:
        parser.error("no instances matched")
    report.update(summary=summary(records),peak_bytes=peak_memory())
    opt.out.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8",newline="\n")
    print("Checked",len(records),"inputs",peak_memory(),"peak bytes")


if __name__ == "__main__":
    main()
