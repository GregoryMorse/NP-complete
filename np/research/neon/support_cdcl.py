"""Check a support prefix independently, optionally continue with CaDiCaL or Atlas."""
import argparse
import collections
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from np.native_sat.bench import verify_model


def header(stream):
    for line in stream:
        words = line.split()
        if words and words[0] != b"c":
            if words[:2] != [b"p", b"cnf"] or len(words) != 4:
                break
            n, m = map(int, words[2:])
            if min(n, m) >= 0:
                return n, m
            break
    raise ValueError("invalid DIMACS header")


def premises(stream, n, m, wanted):
    """Keep only cited clauses. Handle wrapped clauses and multiple zeros per line."""
    result = {}
    clause = []
    idx = 1
    for line in stream:
        words = line.split()
        if not words or words[0] == b"c":
            continue
        if words[0] == b"%":
            break
        for word in words:
            if word == b"0":
                if idx in wanted:
                    result[idx] = tuple(dict.fromkeys(clause))
                clause.clear()
                idx += 1
            else:
                clause.append(int(word))
    if idx != m+1 or clause or result.keys() != wanted:
        raise ValueError("incomplete or inconsistent DIMACS")
    if any(not 1 <= abs(l) <= n for c in result.values() for l in c):
        raise ValueError("invalid premise literal")
    return result


def steps(prefix, n, m):
    """Strictly the deletion-free, positive-hint fragment written by support."""
    with prefix.open("rb") as f:
        for i, line in enumerate(f, m+1):
            values = list(map(int, line.split()))
            end = values.index(0)
            goal, hints = tuple(values[1:end]), values[end+1:-1]
            if (values[0] != i or values[-1] != 0 or not hints
                    or any(h <= 0 or h >= i for h in hints)
                    or len(set(map(abs, goal))) != len(goal)
                    or any(not 1 <= abs(l) <= n for l in goal)):
                raise ValueError(f"invalid addition {i}")
            yield i, goal, hints


def check_prefix(src, prefix):
    """Negate each goal from scratch. Require units, then exactly one conflict."""
    with src.open("rb") as stream:
        n, m = header(stream)
        wanted = {h for _, _, hints in steps(prefix, n, m) for h in hints if h <= m}
        db = premises(stream, n, m, wanted)
    sizes = collections.Counter()
    unique = set()
    for i, goal, hints in steps(prefix, n, m):
        if sizes[0]:
            raise ValueError("proof continues past empty clause")
        true = {-l for l in goal}
        for j, h in enumerate(hints):
            clause = db[h]
            unknown = [l for l in clause if -l not in true]
            if j == len(hints)-1:
                if unknown:
                    raise ValueError(f"no conflict at {i} using {h}")
            elif len(unknown) != 1 or unknown[0] in true:
                raise ValueError(f"non-unit at {i} using {h}")
            else:
                true.add(unknown[0])
        db[i] = goal
        sizes[len(goal)] += 1
        unique.add(tuple(sorted(goal)))
    if not sizes:
        raise ValueError("empty prefix")
    return dict(steps=sum(sizes.values()), units=sizes[1], pairs=sizes[2],
                unique=len(unique), closed=bool(sizes[0]), premises=len(wanted))


def augment(src, prefix, count, output):
    # All additions, including any intermediate clauses, become input m+1..m+k.
    # This preserves both the input IDs and the suffix's starting ID.
    with src.open("rb") as original, output.open("xb") as target:
        n, m = header(original)
        target.write(f"p cnf {n} {m+count}\n".encode())
        for line in original:
            if line.lstrip().startswith(b"%"):
                break
            target.write(line)
        target.write(b"\n")
        for _, goal, _ in steps(prefix, n, m):
            target.write((" ".join(map(str, (*goal, 0)))+"\n").encode())


def handoff(src, prefix, solver, checker, output, timeout=30, atlas=False):
    """Return SAT only for an original model, UNSAT only for original LRAT."""
    info = check_prefix(src, prefix)
    with tempfile.TemporaryDirectory() as name:
        work = Path(name)
        added, suffix = work/"augmented.cnf", work/"tail.lrat"
        pieces = [prefix]
        if not info["closed"]:
            augment(src, prefix, info["steps"], added)
            flags = [] if atlas else ["-q", "--no-binary", "--modelalllits"]
            try:
                p = subprocess.run([solver, *flags, "--lrat", "--seed=0", added, suffix],
                                   capture_output=True, timeout=timeout)
            except subprocess.TimeoutExpired:
                return dict(info, status="TIMEOUT")
            if p.returncode == 10:
                verify_model(src.read_bytes(), p.stdout.decode("ascii").splitlines())
                return dict(info, status="SAT")
            if p.returncode == 0:
                return dict(info, status="UNKNOWN")
            if p.returncode != 20:
                raise RuntimeError(f"solver failed {p.returncode} {p.stderr[-300:]!r}")
            pieces.append(suffix)
        combined = work/"verified.lrat"
        with combined.open("xb") as out:
            for piece in pieces:
                with piece.open("rb") as f:
                    shutil.copyfileobj(f, out)
        replay = subprocess.run([checker, src, combined], capture_output=True, timeout=300)
        if replay.returncode or b"c VERIFIED" not in replay.stdout.splitlines():
            raise ValueError(f"original-input replay failed {replay.stdout[-480:]!r}")
        with combined.open("rb") as f, output.open("xb") as out:
            shutil.copyfileobj(f, out)
        return dict(info, status="UNSAT")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("--continue-with", nargs=3, type=Path, metavar=("SOLVER", "CHECKER", "NEW_PROOF"))
    parser.add_argument("--timeout", type=float, default=30)
    parser.add_argument("--atlas", action="store_true", help="use Atlas including Hall and parity")
    args = parser.parse_args()
    if args.continue_with:
        result = handoff(args.input, args.prefix, *args.continue_with, args.timeout, args.atlas)
    else:
        result = check_prefix(args.input, args.prefix)
    print(json.dumps(result))
