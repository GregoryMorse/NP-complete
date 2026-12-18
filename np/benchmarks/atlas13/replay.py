"""Unscored retired cases. Run on Linux with the input locks and pinned checker."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

HERE = Path(__file__).resolve().parent
CASES = ("c300445f", "dbbcaa77", "166e1e5a", "37c88155")


def locked():
    cases = {}
    for year, shard in ((10, 1), (11, 0), (12, 0), (12, 1)):
        path = HERE.parent / f"atlas{year}" / f"inputs{shard}.json"
        for c in json.loads(path.read_bytes())["instances"]:
            key = c["gbd"][:8]
            if key in CASES:
                if key in cases or c["result"] != "unsat":
                    raise ValueError(key)
                cases[key] = c
    return [cases[key] for key in CASES]


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def measure(args, rss, limit):
    t = perf_counter()
    p = subprocess.run(["/usr/bin/time", "-q", "-o", rss, "-f", "%M", *args],
                       timeout=limit, capture_output=True, text=True)
    return p, perf_counter()-t, int(rss.read_text())


def trial(c, src, front, checker):
    if sha(src) != c["sha256"]:
        raise ValueError("changed input")
    with TemporaryDirectory() as work:
        proof, rss = Path(work)/"out.lrat", Path(work)/"rss"
        p, elapsed, peak = measure([front, "--lrat", "--seed=0", src, proof], rss, 15)
        fields = next(line for line in p.stdout.splitlines() if line.startswith("c path ")).split()[1:]
        data = dict(zip(fields[::2], fields[1::2], strict=True))
        result = dict(gbd=c["gbd"], path=data["path"], seconds=elapsed, peak_kib=peak)
        if p.returncode == 0 and "s UNKNOWN" in p.stdout and proof.stat().st_size == 0:
            return dict(result, status="UNKNOWN")
        if p.returncode != 20 or "s UNSATISFIABLE" not in p.stdout:
            raise RuntimeError(p.stderr or p.stdout)
        check, seconds, check_peak = measure([checker, src, proof], rss, 60)
        if check.returncode or "c VERIFIED" not in check.stdout.splitlines():
            raise ValueError(check.stdout[-500:])
        with proof.open("rb") as f:
            steps = sum(1 for _ in f)
        if steps != int(data["proof_steps"]):
            raise ValueError("wrong proof length")
        return dict(result, status="UNSAT", check_s=seconds, check_peak_kib=check_peak,
                    steps=steps, bytes=proof.stat().st_size, sha256=sha(proof),
                    **{k:int(data[k]) for k in ("clique","hall","anchors","windows")})


def inspect(src):
    # The four locked files each have one clause per line.
    widths = Counter()
    with src.open("rb") as f:
        for line in f:
            if line.startswith((b"p", b"c")):
                continue
            fields = line.split()
            if not fields or fields[-1] != b"0":
                raise ValueError("expected complete clauses")
            widths[len(fields)-1] += 1
    return dict(sorted(widths.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("front", "checker", "cache"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    front, checker = args.front.resolve(strict=True), args.checker.resolve(strict=True)
    results = []
    for c in locked():
        src = args.cache/(c["gbd"]+".cnf")
        if not src.is_file():
            src = args.cache/(c["gbd"][:8]+".cnf")
        row = trial(c, src, front, checker)
        row["widths"] = inspect(src)
        if sum(row["widths"].values()) != c["m"]:
            raise ValueError("wrong clause count")
        results.append(row)
    print(json.dumps(dict(front=sha(front), checker=sha(checker), records=results), indent=2))


if __name__ == "__main__":
    main()
