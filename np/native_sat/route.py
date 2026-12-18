"""Run a bounded structural process, then one independent CDCL backend if needed."""
import argparse
import math
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from threading import Timer
from time import perf_counter

from np.competitive_sat import verify_drat
from .bench import checker, verify_lrat, verify_model
from .build import EXE, WORK, sha

FRONT = WORK / ("atlas-front"+EXE)
BINARIES = {
    "front": FRONT,
    "cadical": WORK / ("cadical"+EXE),
    "kissat": WORK.parent / "blind25" / ("kissat-solver"+EXE),
}
FLAGS = {"front": ["--lrat"], "cadical": ["-q", "--no-binary", "--modelalllits", "--lrat"],
         "kissat": ["--no-binary"]}


def attempt(engine, src, dest, deadline, seed, *, options=()):
    """Each attempt has private streams. Kill and reap on a wall timeout."""
    if engine=="ae":
        from np.benchmarks.blind25.build import binary
        exe, flags = binary("ae"), FLAGS["kissat"]
    else:
        exe, flags = BINARIES[engine], FLAGS[engine]
    argv = [exe, *flags, *options, f"--seed={seed}", src, dest/"proof"]
    code = None
    with (dest/"answer").open("xb") as out, (dest/"error").open("xb") as err:
        # Timed wait() can poll at 50 ms intervals. A blocking wait plus
        # watchdog avoids discarding a fast result on a short budget.
        with subprocess.Popen(argv, stdout=out, stderr=err) as child:
            timer = Timer(max(0, deadline-perf_counter()), child.kill)
            timer.start()
            try:
                code = child.wait()
            finally:
                timer.cancel()
                timer.join()
    end = perf_counter()
    if code is None or end>deadline:
        return "TIMEOUT", end, {}
    labels = {10: b"SATISFIABLE", 20: b"UNSATISFIABLE", 0: b"UNKNOWN"}
    statuses, stats = [], {}
    with (dest/"answer").open("rb") as f:
        for line in f:
            if line.startswith(b"s "):
                statuses.append(line[2:].strip())
            elif line.startswith(b"c path "):
                fields = line.decode("ascii").split()[1:]
                stats = {k: v if k=="path" else int(v)
                         for k,v in zip(fields[::2], fields[1::2], strict=True)}
            elif line.startswith(b"v ") and code != 10:
                raise RuntimeError("model on a non-SAT answer")
    if code not in labels or statuses != [labels[code]]:
        with (dest/"error").open("rb") as f:
            raise RuntimeError(f"{engine} exit {code}, {statuses!r}, {f.read(400)!r}")
    if code == 0 and (dest/"proof").exists() and (dest/"proof").stat().st_size:
        raise RuntimeError("unexpected proof prefix on UNKNOWN")
    return {10: "SAT", 20: "UNSAT", 0: "UNKNOWN"}[code], end, stats


def solve(src, dest, *, backend="cadical", front_ms=100, seconds=60, seed=0, check_seconds=300):
    """Write the final attempt to a new directory. No preprocessor output reaches CDCL."""
    src, dest = Path(src).resolve(strict=True), Path(dest)
    if (backend not in ("cadical", "kissat", "none") or not src.is_file() or
            not 0 <= seed <= 2_000_000_000 or front_ms < 0 or seconds <= 0 or check_seconds <= 0 or
            not all(math.isfinite(x) for x in (seconds, front_ms, check_seconds)) or
            (backend == "none" and not front_ms)):
        raise ValueError("invalid input, backend or budget")
    dest.mkdir()
    stages = []
    first = perf_counter()
    cutoff = first+seconds
    for engine in (["front"] if front_ms else []) + ([backend] if backend!="none" else []):
        start = perf_counter()
        if start>=cutoff:
            break
        deadline = min(cutoff,first+front_ms/1000) if engine=="front" else cutoff
        stage = dest/engine
        stage.mkdir()
        status, end, stats = attempt(engine,src,stage,deadline,seed)
        stages.append(dict(engine=engine, status=status, seconds=end-start, stats=stats))
        if status in ("TIMEOUT", "UNKNOWN"):
            # Never reuse, publish or append to a partial trace.
            shutil.rmtree(stage)
            continue
        row = dict(status=status, seconds=end-first, stages=stages, engine=engine)
        proof = stage/"proof"
        check = perf_counter()
        if status=="SAT":
            with (stage/"answer").open(encoding="ascii") as f, src.open("rb") as cnf:
                verify_model(cnf,(line.rstrip() for line in f))
            row["certificate"]="model"
        else:
            if not proof.is_file() or not proof.stat().st_size:
                raise ValueError("missing UNSAT certificate")
            if engine=="kissat":
                verify_drat(checker(False), src, proof, timeout=check_seconds)
                row["certificate"]="DRAT"
            else:
                verify_lrat(src, proof, timeout=check_seconds)
                row["certificate"]="LRAT"
            row.update(proof_sha256=sha(proof), trace_bytes=proof.stat().st_size)
        row["check_seconds"]=perf_counter()-check
        return row
    return dict(status=stages[-1]["status"] if stages else "TIMEOUT",
                seconds=perf_counter()-first, stages=stages)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("src", type=Path)
    parser.add_argument("--backend", choices=("cadical","kissat","none"), default="cadical")
    parser.add_argument("--front-ms", type=int, default=100)
    parser.add_argument("--seconds", type=float, default=60)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--proof-prefix", type=Path, help="save a verified .lrat or .drat file")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        dest=Path(work)/"result"
        result=solve(args.src, dest, backend=args.backend, front_ms=args.front_ms,
                     seconds=args.seconds, seed=args.seed)
        for stage in result["stages"]:
            print("c stage", stage["engine"], stage["status"], f"{stage['seconds']:.6f}")
        if result["status"]=="SAT":
            print("s SATISFIABLE")
            with (dest/result["engine"]/"answer").open(encoding="ascii") as stream:
                for line in stream:
                    if line.startswith("v "):
                        sys.stdout.write(line)
            return 10
        if result["status"]=="UNSAT":
            if args.proof_prefix:
                path=Path(f"{args.proof_prefix}.{result['certificate'].lower()}")
                with (dest/result["engine"]/"proof").open("rb") as source, path.open("xb") as out:
                    shutil.copyfileobj(source,out)
            print("c verified",result["certificate"])
            print("s UNSATISFIABLE")
            return 20
        print("s UNKNOWN")
        return 0


if __name__=="__main__":
    sys.exit(main())
