"""Run a bounded structural process, then one independent CDCL backend if needed."""
import argparse
import math
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from threading import Event, Timer
from time import perf_counter

from np.competitive_sat import verify_drat
from . import proof_io
from .bench import checker, verify_lrat, verify_model
from .build import EXE, WORK, sha

PROOF_MS = 5000  # Absolute frontend window, clipped to the remaining solve budget.
FRONT = WORK / ("atlas-front"+EXE)
BINARIES = {
    "front": FRONT,
    "cadical": WORK / ("cadical"+EXE),
    "kissat": WORK.parent / "blind25" / ("kissat-solver"+EXE),
}
FLAGS = {"front": ["--lrat"], "cadical": ["-q", "--no-binary", "--modelalllits", "--lrat"],
         "kissat": ["--no-binary"]}


def attempt(engine, src, dest, deadline, seed, *, options=(), proof_mode="text",
            completion_deadline=None, support_deadline=None, binary_deadline=None,
            proof_deadline=None):
    """Each attempt has private streams. Kill and reap on a wall timeout."""
    if engine=="ae":
        from np.benchmarks.blind25.build import binary
        exe, flags = binary("ae"), FLAGS["kissat"]
    else:
        exe, flags = BINARIES[engine], FLAGS[engine]
    mode = proof_io.policy(engine,proof_mode)
    if mode!="text":
        flags=[f for f in flags if f!="--no-binary"]
    io_stats = {}
    argv = [exe, *flags, *options, f"--seed={seed}", src, dest/"proof"]
    code = None
    with (dest/"answer").open("xb") as out, (dest/"error").open("xb") as err:
        # Timed wait() can poll at 50 ms intervals. A blocking wait plus
        # watchdog avoids discarding a fast result on a short budget.
        with subprocess.Popen(argv, stdout=out, stderr=err) as child:
            stopped = Event()

            def expire():
                nonlocal deadline
                # Read only at deadlines. A proof may commit after an earlier
                # candidate marker. All limits are absolute, never additive.
                windows = {b"c transport-ready": ("planning",completion_deadline),
                           b"c support-ready": ("support",support_deadline),
                           b"c binary-ready": ("binary",binary_deadline),
                           b"c proof-ready": ("proof",proof_deadline)}
                while engine=="front" and any(t and t>deadline for _,t in windows.values()):
                    try:
                        with (dest/"answer").open("rb") as stream:
                            lines = stream.read(256).split(b"\n")[:-1]
                    except OSError:
                        break
                    until = deadline
                    for line in lines:
                        key = line.removesuffix(b"\r")
                        if key not in windows:
                            break
                        name, limit = windows[key]
                        if limit and limit>until:
                            grant, until = name, limit
                    if until<=deadline:
                        break
                    deadline = until
                    io_stats[grant+"_extension"] = 1
                    if stopped.wait(max(0,deadline-perf_counter())):
                        return
                child.kill()

            timer = Timer(max(0, deadline-perf_counter()), expire)
            timer.start()
            try:
                code = (proof_io.wait(child,dest/"proof",io_stats)
                        if mode=="binary-drop" else child.wait())
            finally:
                stopped.set()
                timer.cancel()
                timer.join()
    end = perf_counter()
    if code is None or end>deadline:
        return "TIMEOUT", end, io_stats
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
    stats.update(io_stats)
    return {10: "SAT", 20: "UNSAT", 0: "UNKNOWN"}[code], end, stats


def solve(src, dest, *, backend="cadical", front_ms=100, seconds=60, seed=0, check_seconds=300,
          proof_mode="auto", planning_ms=3000, support_ms=6000, binary_ms=600, proof_ms=PROOF_MS):
    """Write the final attempt to a new directory. No preprocessor output reaches CDCL."""
    src, dest = Path(src).resolve(strict=True), Path(dest)
    if (backend not in ("cadical", "kissat", "ae", "none") or proof_mode not in proof_io.MODES or not src.is_file() or
            not 0 <= seed <= 2_000_000_000 or seconds <= 0 or check_seconds <= 0 or
            min(front_ms,planning_ms,support_ms,binary_ms,proof_ms)<0 or
            not all(math.isfinite(x) for x in (seconds, front_ms, planning_ms, support_ms, binary_ms, proof_ms, check_seconds)) or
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
        mode=proof_io.policy(engine,proof_mode)
        status, end, stats = attempt(engine,src,stage,deadline,seed,proof_mode=mode,
                                     completion_deadline=min(cutoff,first+planning_ms/1000),
                                     support_deadline=min(cutoff,first+support_ms/1000),
                                     binary_deadline=min(cutoff,first+binary_ms/1000),
                                     proof_deadline=min(cutoff,first+proof_ms/1000))
        stages.append(dict(engine=engine, status=status, seconds=end-start, stats=stats, proof_mode=mode))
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
            row["binary"]=mode!="text"
            if row["binary"]:
                lrat=engine=="cadical"
                row.update(proof_io.check(src,proof,lrat,check_seconds))
                row["certificate"]="LRAT" if lrat else "DRAT"
            elif engine in ("kissat","ae"):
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
    parser.add_argument("--backend", choices=("cadical","kissat","ae","none"), default="cadical")
    parser.add_argument("--front-ms", type=int, default=100)
    parser.add_argument("--planning-ms", type=int, default=3000,
                        help="total frontend time after transport recognition (0 disables extension)")
    parser.add_argument("--support-ms", type=int, default=6000,
                        help="total time for dense support candidates (0 disables extension)")
    parser.add_argument("--binary-ms", type=int, default=600,
                        help="total time for binary choice candidates (0 disables extension)")
    parser.add_argument("--proof-ms", type=int, default=PROOF_MS,
                        help="total time for a committed structural proof (default %(default)s ms, 0 disables extension)")
    parser.add_argument("--seconds", type=float, default=60)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--proof-mode",choices=proof_io.MODES,default="auto")
    parser.add_argument("--proof-prefix", type=Path, help="save the verified proof (.lrat, .drat, .blrat or .bdrat)")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        dest=Path(work)/"result"
        result=solve(args.src, dest, backend=args.backend, front_ms=args.front_ms,
                     seconds=args.seconds, seed=args.seed, proof_mode=args.proof_mode, planning_ms=args.planning_ms,
                     support_ms=args.support_ms, binary_ms=args.binary_ms, proof_ms=args.proof_ms)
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
                ext=("b" if result["binary"] else "")+result["certificate"].lower()
                path=Path(f"{args.proof_prefix}.{ext}")
                with (dest/result["engine"]/"proof").open("rb") as source, path.open("xb") as out:
                    shutil.copyfileobj(source,out)
            print("c verified",result["certificate"])
            print("s UNSATISFIABLE")
            return 20
        print("s UNKNOWN")
        return 0


if __name__=="__main__":
    sys.exit(main())
