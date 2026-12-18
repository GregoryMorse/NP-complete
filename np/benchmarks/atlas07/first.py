"""Post-selection diagnostic. Retain the first bit of each adjacent comparison."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from time import perf_counter

from np.benchmarks.atlas06.cases import cases
from np.benchmarks.blind25.data import WORK, cnf
from np.native_sat.bench import verify_lrat
from np.native_sat.build import sha
from np.native_sat.rewrite.run import BINARY, metadata
from np.native_sat.route import attempt
from .trials import TARGETS


def restrict(root):
    info, mapping = metadata(root)
    blocks = [list(map(int, row.split()[:-1])) for row in (root/"blocks").read_text().splitlines()]
    real = {mapping.get(v, v) for v in range(1, info["n"]+1)}
    lines = (root/"rewrite.cnf").read_text().splitlines()[1:]
    m, last, *ids = map(int, (root/"ids").read_text().split())
    if m != len(lines):
        raise ValueError("ID count changed")
    kept, drop = [], []
    for line, i in zip(lines, ids, strict=True):
        if all(abs(int(l)) in real for l in line.split()[:-1]):
            kept.append((i, line))
        else:
            drop.append(i)
    if len(kept) != info["m"]+len(blocks)-1:
        raise ValueError("unexpected number of retained clauses")
    leaders = [mapping[abs(r[0])]*(1 if r[0] > 0 else -1) for r in blocks]
    actual = {line for _, line in kept}
    if not all(f"{-a} {b} 0" in actual for a, b in zip(leaders, leaders[1:])):
        raise ValueError("missing first-bit comparison")
    with (root/"prefix").open("a", encoding="ascii") as proof:
        print(last, "d", *drop, 0, file=proof)
    with (root/"ids").open("w", encoding="ascii") as index:
        print(len(kept), last, file=index)
        for i, _ in kept:
            print(i, file=index)
    with (root/"short.cnf").open("x", encoding="ascii") as f:
        print("p cnf", info["variables"], len(kept), file=f)
        for _, line in kept:
            print(line, file=f)
    return len(blocks)-1


def trial(i):
    seed, family = divmod(i, len(TARGETS))
    case = next(c for c in cases() if c["family"] == TARGETS[family])
    src = cnf(case["gbd"])
    if sha(src) != case["sha256"]:
        raise ValueError("input changed")
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        root = Path(tmp)/"candidate"
        job = root/"backend"
        start = perf_counter()
        subprocess.run([BINARY, "chain", "lrat", src, root], check=True, timeout=5)
        retained = restrict(root)
        job.mkdir()
        status, _, _ = attempt("cadical", root/"short.cnf", job, start+10, seed)
        if status not in ("UNSAT", "TIMEOUT"):
            raise ValueError(status)
        row = dict(family=case["family"], seed=seed, comparisons=retained)
        if status == "UNSAT":
            subprocess.run([BINARY, "join", root], check=True, timeout=max(0, start+10-perf_counter()))
        row.update(status=status, seconds=perf_counter()-start)
        if status == "UNSAT":
            if row["seconds"] > 10:
                raise ValueError("late proof")
            check = perf_counter()
            verify_lrat(src, root/"prefix", timeout=120)
            row.update(check_s=perf_counter()-check, sha256=sha(root/"prefix"))
        return row


if __name__ == "__main__":
    if sys.argv[1] == "collect":
        print(json.dumps([json.loads((WORK/f"first07-{i}.json").read_bytes()) for i in range(9)], indent=2))
    else:
        job_id = int(sys.argv[1])
        (WORK/f"first07-{job_id}.json").write_text(json.dumps(trial(job_id)))
