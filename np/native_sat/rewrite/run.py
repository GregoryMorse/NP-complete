"""Opt-in certified rewriting with an uninterrupted, stock CDCL backend."""
import argparse
import math
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from time import perf_counter, sleep

from np.competitive_sat import verify_drat
from ..bench import checker, verify_lrat, verify_model
from ..build import sha
from ..route import attempt
from .build import BINARY

MODES = ("stock", "factor", "structural", "bva", "sbva", "sym", "lex", "chain", "relabel", "adaptive", "auto", "pairs", "pairs-relabel")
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


PAIR_MODES = ("pairs", "pairs-relabel")
ADAPTIVE = ("adaptive", "auto", *PAIR_MODES)
CHAINS = ("lex", "chain", "relabel", *ADAPTIVE)
DECISION = "k r width passes power runner multiplicity slice ir_nodes".split()


def adaptive(src, root, cutoff, screen_ms, emit_ms, passes, width, mode="adaptive"):
    """Use a separate emission budget only once all required swaps are verified."""
    argv = [BINARY, mode, "lrat", src, root, str(passes), str(width)]
    start = perf_counter()
    screen = min(cutoff, start+screen_ms/1000)
    deadline = screen
    ready = root/"ready"
    seen = None
    with subprocess.Popen(argv) as child:
        while True:
            code = child.poll()
            now = perf_counter()
            if now > deadline:
                if code is None:
                    child.kill()
                child.wait()
                return "cap", {"limit": "discovery" if seen is None else "emission"}
            if seen is None and ready.is_file():
                seen = now
                deadline = min(cutoff, seen+emit_ms/1000)
            if code is not None:
                if code:
                    raise subprocess.CalledProcessError(code, argv)
                break
            sleep(min(0.001, deadline-now))
    if not (root/"stats").exists():
        return "skip", {}
    if seen is None:
        raise RuntimeError("rewrite finished without a verified plan")
    info = dict(zip(DECISION, map(int, ready.read_text().split()), strict=True))
    if (root/"matrix").is_file():
        info["action"] = "pairs"
    return "applied", dict(info, discovery_s=seen-start)


def screen(src):
    """Return frontend seconds and eligibility for the automatic block scan."""
    with src.open("rb") as f:
        lines = f.read(65536).splitlines()
    small = src.stat().st_size <= 8_000_000
    for i, line in enumerate(lines):
        words = line.split()
        if words[:2] == [b"p", b"cnf"] and len(words) == 4:
            n, m = map(int, words[2:])
            sample = lines[i+1:i+513]
            binary = len(sample)>=128 and sum(len(r.split())==3 for r in sample)*10>=9*len(sample)
            small = small and (m<=120_000 or (n<=12_000 and m<=300_000 and binary))
            if n<=1_000_000 and 1_500_000<m<=10_000_000 and len(sample)==512:
                units=sum(len(row.split())==2 for row in sample)
                pairs=sum(len(row.split())==3 for row in sample)
                if units>=16 and pairs>=128 and units+pairs>=500:
                    return 2.0, False
            if (n and m >= 64*n and len(sample) >= 128 and
                    sum(len(r.split()) == 3 for r in sample)*10 >= 9*len(sample)):
                return 4.0, small
            # Dense choice problems may need to stream a large Hall trace.
            if n<=100_000 and 30_000<m<=800_000 and (binary or any(
                    17<=len(line.split())<=81 for line in sample)):
                return 0.6, small
            break
    return 0.15, small


def solve(src, dest, mode, backend, *, seconds=10, cap_ms=250, seed=0, check_seconds=120,
          screen_ms=90, emit_ms=1500, passes=0, width=0):
    """A cap miss discards the entire prefix and uses the original file."""
    src, dest = Path(src).resolve(strict=True), Path(dest)
    if (mode not in MODES or backend not in ("cadical", "kissat", "ae", "cadical-factor") or
            (backend in ("ae","cadical-factor") and mode not in ("stock",*ADAPTIVE)) or
            (mode == "structural" and backend != "kissat") or not src.is_file() or
            not all(math.isfinite(x) and x > 0 for x in (seconds, cap_ms, check_seconds, screen_ms, emit_ms)) or
            not 0 <= passes <= 256 or not 0 <= width <= 4096 or
            ((passes or width) and mode not in ADAPTIVE) or
            not 0 <= seed <= 2_000_000_000):
        raise ValueError("invalid backend, input or limits")
    options = {"factor": ["--factor=true"], "structural": ["--factorstructural=true"]}
    dest.mkdir()
    root = dest/"work"
    requested = backend
    start = perf_counter()
    cutoff = start+seconds
    stage, info, mapping, extra = "stock", {}, {}, {}
    status = None
    eligible = True
    if mode == "auto":
        front = dest/"front"
        front.mkdir()
        allowance, eligible = screen(src)
        front_status, end, stats = attempt("front", src, front, min(cutoff,start+allowance), seed,
                                           completion_deadline=min(cutoff,start+3.0))
        if stats.get("planning_extension"):
            extra["planning_extension"]=1
        extra.update(front_s=end-start, front_status=front_status, path=stats.get("path"))
        if front_status in ("SAT", "UNSAT"):
            job, status, stage, backend = front, front_status, "front", "front"
        else:
            shutil.rmtree(front)
    before = perf_counter()
    if not status and not eligible:
        stage = "size"
    elif not status and mode in ADAPTIVE:
        stage, decision = adaptive(src, root, cutoff, screen_ms, emit_ms, passes, width,
                                   mode if mode in PAIR_MODES else "adaptive")
        extra.update(decision)
    elif mode in ("bva", "sbva", "sym", "lex", "chain", "relabel"):
        deadline = min(cutoff, start+cap_ms/1000)
        prefix_fmt = "lrat" if backend == "cadical" or mode in CHAINS else "drat"
        try:
            subprocess.run([BINARY, mode, prefix_fmt, src, root], check=True,
                           timeout=max(0, deadline-perf_counter()))
            if perf_counter() > deadline:
                stage = "cap"
            elif (root/"stats").exists():
                stage = "applied"
            else:
                stage = "skip"
        except subprocess.TimeoutExpired:
            stage = "cap"
    if stage == "applied":
        info, mapping = metadata(root)
        if mode in CHAINS:
            backend = "cadical"
    factor = mode=="factor" or backend=="cadical-factor"
    if backend=="cadical-factor":
        backend="cadical"
    fmt = "drat" if backend in ("kissat","ae") else "lrat"
    row = dict(mode=mode, backend=backend, requested=requested, stage=stage,
               rewrite_s=perf_counter()-before, **info, **extra)
    if status is None:
        root.mkdir(exist_ok=True)
        job = root/"backend"
        job.mkdir()
        target = root/"rewrite.cnf" if info else src
        if perf_counter() >= cutoff:
            return dict(row, status="TIMEOUT", seconds=perf_counter()-start)
        status, _, _ = attempt(backend, target, job, cutoff, seed, options=options.get("factor" if factor else mode, ()))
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
    if factor and backend == "cadical" and status in ("SAT", "UNSAT"):
        from .factor import order_rat, project_model
        if status == "SAT":
            project_model(src, answer, root/"original-model")
            answer = root/"original-model"
        else:
            try:
                row["rat_reordered"] = order_rat(proof, root/"ordered.lrat", cutoff)
            except TimeoutError:
                return dict(row, status="TIMEOUT", seconds=perf_counter()-start)
            proof = root/"ordered.lrat"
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
    parser.add_argument("--mode", default="auto", choices=MODES)
    parser.add_argument("--backend", choices=("cadical", "kissat", "ae", "cadical-factor"), default="cadical")
    parser.add_argument("--seconds", type=float, default=60)
    parser.add_argument("--cap-ms", type=int, default=250)
    parser.add_argument("--screen-ms", type=int, default=90)
    parser.add_argument("--emit-ms", type=int, default=1500)
    parser.add_argument("--passes", type=int, default=0, help="maximum completed selection passes, 0 for automatic")
    parser.add_argument("--width", type=int, default=0, help="key width, 0 for automatic")
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--proof", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        dest = Path(work)/"result"
        row = solve(args.src, dest, args.mode, args.backend, seconds=args.seconds,
                    cap_ms=args.cap_ms, seed=args.seed, screen_ms=args.screen_ms,
                    emit_ms=args.emit_ms, passes=args.passes, width=args.width)
        print("c backend", row["backend"], "path", row.get("path"), "width", row.get("width"), "passes", row.get("passes"))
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
