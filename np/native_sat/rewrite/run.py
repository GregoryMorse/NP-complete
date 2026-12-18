"""Opt-in certified rewriting with an uninterrupted, stock CDCL backend."""
import argparse
import math
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from time import perf_counter

from np.competitive_sat import verify_drat
from ..bench import checker, verify_lrat, verify_model
from ..build import sha
from ..route import attempt
from .build import BINARY

MODES = ("stock", "factor", "structural", "bva", "sbva", "sym", "lex", "chain", "relabel")
FIELDS = "n m variables clauses moves touched additions ties".split()


def metadata(root):
    data, mapping = (root/"stats").read_text("ascii").splitlines()
    info = dict(zip(FIELDS, map(int, data.split()), strict=True))
    pairs = list(map(int, mapping.split()))
    if pairs.pop() or len(pairs) % 2:
        raise ValueError("invalid projection")
    return info, dict(zip(pairs[::2], pairs[1::2], strict=True))


def project(answer, info, mapping, target):
    """The variables assigned by the backend include fresh image coordinates."""
    vals = bytearray(info["variables"]+1)
    done = False
    with answer.open(encoding="ascii") as f:
        for line in f:
            if line.startswith("v "):
                for l in map(int, line.split()[1:]):
                    if done or abs(l) >= len(vals) or vals[abs(l)]:
                        raise ValueError("invalid backend model")
                    if l:
                        vals[abs(l)] = 1 if l > 0 else 2
                    else:
                        done = True
    if not done or vals.count(0) != 1:
        raise ValueError("incomplete backend model")
    with target.open("x", encoding="ascii") as out:
        print("s SATISFIABLE", file=out)
        for start in range(1, info["n"]+1, 16):
            print("v", *(i if vals[mapping.get(i, i)] == 1 else -i
                         for i in range(start, min(start+16, info["n"]+1))), file=out)
        print("v 0", file=out)


def solve(src, dest, mode, backend, *, seconds=10, cap_ms=250, seed=0, check_seconds=120):
    """A cap miss discards the entire prefix and uses the original file."""
    src, dest = Path(src).resolve(strict=True), Path(dest)
    if (mode not in MODES or backend not in ("cadical", "kissat") or
            (mode == "structural" and backend != "kissat") or not src.is_file() or
            not all(math.isfinite(x) and x > 0 for x in (seconds, cap_ms, check_seconds)) or
            not 0 <= seed <= 2_000_000_000):
        raise ValueError("invalid backend, input or limits")
    options = {"factor": ["--factor=true"], "structural": ["--factorstructural=true"]}
    dest.mkdir()
    root = dest/"work"
    fmt = "lrat" if backend == "cadical" else "drat"
    start = perf_counter()
    cutoff = start+seconds
    stage, info, mapping = "stock", {}, {}
    if mode in ("bva", "sbva", "sym", "lex", "chain", "relabel"):
        deadline = min(cutoff, start+cap_ms/1000)
        try:
            subprocess.run([BINARY, mode, fmt, src, root], check=True,
                           timeout=max(0, deadline-perf_counter()))
            if perf_counter() > deadline:
                stage = "cap"
            elif (root/"stats").exists():
                info, mapping = metadata(root)
                stage = "applied"
            else:
                stage = "skip"
        except subprocess.TimeoutExpired:
            stage = "cap"
    stage_time = perf_counter()-start
    row = dict(mode=mode, backend=backend, stage=stage, rewrite_s=stage_time, **info)
    root.mkdir(exist_ok=True)
    job = root/"backend"
    job.mkdir()
    target = root/"rewrite.cnf" if info else src
    if perf_counter() >= cutoff:
        return dict(row, status="TIMEOUT", seconds=perf_counter()-start)
    status, _, _ = attempt(backend, target, job, cutoff, seed, options=options.get(mode, ()))
    proof, answer = job/"proof", job/"answer"
    if status == "UNSAT":
        if not proof.is_file() or not proof.stat().st_size:
            raise ValueError("missing backend proof")
        if info:
            if fmt == "lrat":
                try:
                    subprocess.run([BINARY, "join", root], check=True, timeout=max(0, cutoff-perf_counter()))
                except subprocess.TimeoutExpired:
                    return dict(row, status="TIMEOUT", seconds=perf_counter()-start)
            else:
                with proof.open("rb") as f, (root/"prefix").open("ab") as out:
                    shutil.copyfileobj(f, out)
            proof = root/"prefix"
    elif status == "SAT" and info:
        project(answer, info, mapping, root/"decoded")
        answer = root/"decoded"
    elapsed = perf_counter()-start
    if status in ("TIMEOUT", "UNKNOWN") or elapsed > seconds:
        return dict(row, status="TIMEOUT", seconds=elapsed)
    check = perf_counter()
    if status == "SAT":
        with answer.open(encoding="ascii") as f, src.open("rb") as cnf:
            verify_model(cnf, (line.rstrip() for line in f))
        answer.rename(dest/"answer")
        row.update(certificate="model")
    else:
        try:
            if fmt == "lrat":
                verify_lrat(src, proof, timeout=check_seconds)
            else:
                verify_drat(checker(False), src, proof, timeout=check_seconds)
        except subprocess.TimeoutExpired:
            return dict(row, status="CHECK_TIMEOUT", seconds=elapsed,
                        check_s=perf_counter()-check, proof_bytes=proof.stat().st_size,
                        unchecked_sha256=sha(proof))
        proof.rename(dest/"proof")
        row.update(certificate=fmt.upper(), proof_bytes=(dest/"proof").stat().st_size)
    row["check_s"] = perf_counter()-check
    row["sha256"] = sha(dest/("answer" if status == "SAT" else "proof"))
    return dict(row, status=status, seconds=elapsed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("src", type=Path)
    parser.add_argument("--mode", required=True, choices=MODES)
    parser.add_argument("--backend", choices=("cadical", "kissat"), default="cadical")
    parser.add_argument("--seconds", type=float, default=60)
    parser.add_argument("--cap-ms", type=int, default=250)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--proof", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        dest = Path(work)/"result"
        row = solve(args.src, dest, args.mode, args.backend, seconds=args.seconds,
                    cap_ms=args.cap_ms, seed=args.seed)
        print("c rewrite", row["stage"], "moves", row.get("moves", 0), "seconds", row["rewrite_s"])
        if row["status"] == "SAT":
            with (dest/"answer").open(encoding="ascii") as f:
                for line in f:
                    if line.startswith(("s ", "v ")):
                        sys.stdout.write(line)
            return 10
        if row["status"] == "UNSAT":
            if args.proof:
                with (dest/"proof").open("rb") as f, args.proof.open("xb") as out:
                    shutil.copyfileobj(f, out)
            print("c verified", row["certificate"])
            print("s UNSATISFIABLE")
            return 20
        print("s UNKNOWN")
        return 0


if __name__ == "__main__":
    sys.exit(main())
