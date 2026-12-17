"""Continue from a verified unit-only support prefix on a streamed residual."""
import argparse
from array import array
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

from np.research.neon.support_cdcl import check_prefix, header, steps


def clauses(path):
    with path.open("rb") as src:
        _, total = header(src)
        row = []
        for line in src:
            tokens = line.split()
            if not tokens or tokens[0] == b"c":
                continue
            if tokens[0] == b"%":
                break
            for x in map(int, tokens):
                if x:
                    row.append(x)
                else:
                    yield row
                    row = []
                    total -= 1
        if row or total:
            raise ValueError("invalid DIMACS")


def units(src, prefix):
    with src.open("rb") as f:
        n, m = header(f)
    fixed = {}
    for i, goal, hints in steps(prefix, n, m):
        if len(goal) != 1 or goal[0] in fixed or -goal[0] in fixed:
            raise ValueError("expected distinct consistent units")
        fixed[goal[0]] = i
    if not fixed:
        raise ValueError("expected a nonempty prefix")
    return n, m, fixed


def validate_sat(src, prefix, stdout):
    n, _, fixed = units(src, prefix)
    model = bytearray(n+1)
    end = False
    for line in stdout.splitlines():
        if line.startswith(b"v "):
            for x in map(int, line.split()[1:]):
                if end or abs(x)>n or model[abs(x)]:
                    raise ValueError("invalid model")
                if not x:
                    end = True
                else:
                    model[abs(x)] = 1 if x>0 else 2
    for x in fixed:
        model[abs(x)] = 1 if x>0 else 2
    if not end or model.count(0) != 1:
        raise ValueError("incomplete model")
    for row in clauses(src):
        if not any(model[abs(x)] == (1 if x>0 else 2) for x in row):
            raise ValueError("model fails on original input")
    return model


def rebase(src, prefix, suffix, dst):
    """Prove each shortening by units, then match the residual's active database."""
    _, m, fixed = units(src, prefix)
    keep = array("I", [0])
    discard = array("I")
    first = m+len(fixed)
    last = first
    with dst.open("xb") as out:
        with prefix.open("rb") as f:
            shutil.copyfileobj(f, out)
        for i, row in enumerate(clauses(src), 1):
            if any(x in fixed for x in row):
                discard.append(i)
                continue
            hints = list(dict.fromkeys(fixed[-x] for x in row if -x in fixed))
            if not hints:
                keep.append(i)
                continue
            discard.append(i)
            last += 1
            keep_row = [x for x in row if -x not in fixed]
            out.write((" ".join(map(str, [last, *keep_row, 0, *hints, i, 0]))+"\n").encode())
            if not keep_row:
                return
        discard.extend(range(m+1, first+1))
        for i in range(0, len(discard), 4096):
            out.write(f"{last} d ".encode())
            out.write((" ".join(map(str, discard[i:i+4096]))+" 0\n").encode())
        # Residual inputs are the kept originals, then the shortened clauses.
        # All subsequent IDs have the same shift. Preserve signed RAT hints.
        shift = first-(len(keep)-1)
        def translate(x):
            if x < 0:
                return -translate(-x)
            return keep[x] if x < len(keep) else x+shift
        with suffix.open("rb") as tail:
            for line in tail:
                words = line.split()
                if not words:
                    continue
                new = [int(words[0])+shift]
                if words[1] == b"d":
                    new.extend(["d", *(translate(int(t)) for t in words[2:])])
                else:
                    end = words.index(b"0", 1)
                    new.extend(map(int, words[1:end+1]))
                    new.extend(translate(int(t)) for t in words[end+1:])
                out.write((" ".join(map(str, new))+"\n").encode())


def trial(src, prefix, reducer, cadical, checker, work, seconds=5, seed=0):
    """Caller checks the prefix. Always verify final results against the original."""
    case, tail = src, work/"tail.lrat"
    info = {}
    if prefix:
        case = work/"residual.cnf"
        start = time.perf_counter()
        proc = subprocess.run([reducer, src, prefix, case], check=True, capture_output=True)
        info.update(json.loads(proc.stdout), reduce_seconds=round(time.perf_counter()-start, 6),
                    bytes=case.stat().st_size)
    cmd = [cadical, "-q", "--no-binary", "--modelalllits", "--lrat", f"--seed={seed}", case, tail]
    start = time.perf_counter()
    try:
        p = subprocess.run(cmd, capture_output=True, timeout=seconds)
    except subprocess.TimeoutExpired:
        return dict(info, status="TIMEOUT", seconds=seconds)
    elapsed = time.perf_counter()-start
    if elapsed > seconds:
        return dict(info, status="TIMEOUT", seconds=seconds)
    info["seconds"] = round(elapsed, 6)
    if p.returncode == 10:
        if prefix:
            validate_sat(src, prefix, p.stdout)
        else:
            from np.native_sat.bench import verify_model
            verify_model(src.read_bytes(), p.stdout.decode("ascii").splitlines())
        return dict(info, status="SAT")
    if p.returncode == 20:
        full = work/"original.lrat"
        if prefix:
            rebase(src, prefix, tail, full)
        else:
            tail.rename(full)
        replay = subprocess.run([checker, src, full], capture_output=True, timeout=300)
        if replay.returncode or b"c VERIFIED" not in replay.stdout.splitlines():
            raise ValueError(f"original replay failed {replay.stdout[-480:]!r}")
        return dict(info, status="UNSAT")
    raise RuntimeError(f"solver exit {p.returncode} {p.stderr[-300:]!r}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("input", "prefix", "reducer", "cadical", "checker", "new_proof"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--timeout", type=float, default=30)
    a = parser.parse_args()
    meta = check_prefix(a.input, a.prefix)
    if meta["units"] != meta["steps"]:
        parser.error("use an incomplete units-only prefix")
    units(a.input, a.prefix)
    with tempfile.TemporaryDirectory() as name:
        work = Path(name)
        result = trial(a.input, a.prefix, a.reducer.resolve(), a.cadical.resolve(),
                       a.checker.resolve(), work, a.timeout)
        if result["status"] == "UNSAT":
            with (work/"original.lrat").open("rb") as source, a.new_proof.open("xb") as f:
                shutil.copyfileobj(source, f)
        print(json.dumps(result))
