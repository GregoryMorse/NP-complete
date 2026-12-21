"""Unscored focus census and a retired signed-counter control after both shards finish."""
from collections import Counter
from contextlib import redirect_stdout
import json
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from np.benchmarks.atlas08.panel import cnf, get
from np.benchmarks.atlas33.strict import clauses
from . import run
from .replay import evaluate

RETIRED = dict(gbd="0fa8623240b5c14c1308f863a6dc88ab",
               digest="535250eef34edfaeba3c979e081c140df15e95912b3ca41894f5a93564f70bc5",
               n=13313, m=26968, result="unsat")


def describe(src, case):
    # Necessary conditions at the frozen omission entry point. Passing
    # these tests does not establish that a chain or clique cover exists.
    used, widths, degree = set(), Counter(), Counter()
    for row in clauses(src, case):
        used.update(map(abs, row))
        widths[len(row)] += 1
        if len(row) == 2:
            degree.update(row)
    result = dict(gbd=case["gbd"], active=len(used), widths=dict(sorted(widths.items())))
    if case["n"] > 30000 or case["m"] > 50000:
        return dict(result, screen="size")
    if not widths[3]:
        return dict(result, screen="no ternaries")
    inputs = set()
    for row in clauses(src, case):
        if len(row) == 2 and min(map(degree.get, row)) >= 3:
            inputs.update(row)
    result["signed_inputs"] = len(inputs)
    if not inputs or any(-x in inputs for x in inputs) or len(inputs) > 160:
        return dict(result, screen="demand set")
    steps = Counter(-x for row in clauses(src, case) if len(row) == 3
                    for x in row if -x in inputs)
    limit = max(steps.values(), default=0)+1
    k = len(inputs)-1-limit
    return dict(result, limit=limit, groups=k,
                screen="candidate" if limit >= 2 and 2 <= k <= 30 else "rank bounds")


def counter_controls():
    # The entire original formula is also run after changing the solver.
    # Dropping all units is a relaxation. Complementing every variable
    # renames both the inputs and the private threshold flags.
    with redirect_stdout(sys.stderr):
        rec = get({"gbd": RETIRED["gbd"]})
    path = cnf(RETIRED["gbd"])
    if rec["sha256"] != RETIRED["digest"]:
        raise ValueError("retired control changed")
    rows = list(clauses(path, RETIRED))
    for mode in ("original", "unpadded", "complemented"):
        with TemporaryDirectory(dir=".") as scratch:
            src, case = path, RETIRED.copy()
            if mode != "original":
                sign = -1 if mode == "complemented" else 1
                case["m"] = sum(len(row)>1 for row in rows)
                src = Path(scratch)/"counter.cnf"
                with src.open("x") as f:
                    print("p cnf", case["n"], case["m"], file=f)
                    for row in rows:
                        if len(row)>1:
                            print(*(sign*x for x in row), 0, file=f)
            ans = evaluate(src, case, "31", {})
            yield dict(mode=mode, sha256=run.sha(src), clauses=case["m"], **ans)


def main():
    data = json.loads(run.OUT.read_bytes())
    inputs = json.loads(run.LOCK.read_bytes())
    if (run.identity() != json.loads(run.PLAN.read_bytes()) or data["shard"] != 1
            or data["lock"] != run.sha(run.LOCK) or inputs["plan"] != run.sha(run.PLAN)):
        raise ValueError("archive mismatch")
    hits = {t["gbd"] for t in data["trials"] if t.get("engine") == "front"
            and t["arm"].startswith("31-") and t["status"] in ("SAT", "UNSAT")}
    records = []
    for case in inputs["instances"]:
        path = cnf(case["gbd"])
        if run.sha(path) != case["sha256"]:
            raise ValueError("input drift")
        row = describe(path, case)
        if case["gbd"] not in hits:
            row["direct"] = evaluate(path, case, "31", {})
        records.append(row)
    print(json.dumps(dict(measurements=run.sha(run.OUT), script=run.sha(Path(__file__)),
                          records=records, controls=list(counter_controls())), indent=2))


if __name__ == "__main__":
    main()
