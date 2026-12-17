"""Recheck the tightened, post-hoc density screen on the same retired panel."""
import argparse
import json
from pathlib import Path

from np.research.neon.support_census import HERE, REFERENCE, cnf, inputs, isolated, sha


def run(solver, study, folder):
    prior = {r["gbd"]: r for r in json.loads(study.read_bytes())["records"]}
    checker = REFERENCE/"lrat-check"
    report = dict(solver=sha(solver), checker=sha(checker), study=sha(study),
                  source=sha(HERE/"support.cpp"), driver=sha(__file__), records=[])
    folder.mkdir()
    for suite, x, digest in inputs():
        gbd = x["gbd"]
        src = cnf(gbd)
        before = prior[gbd]
        if sha(src) != digest or before["sha256"] != digest:
            raise ValueError(f"input mismatch {gbd}")
        mode = "auto" if "auto" in before else "gate"
        old = before[mode]
        row = dict(gbd=gbd, family=x["family"], mode=mode, previous=old["passed"])
        report["records"].append(row)
        for i in range(3 if old["closed"] else 1):
            proof = folder/f"{gbd}-{i}.lrat"
            s = isolated(solver, src, proof, mode)
            if s["closed"] != old["closed"]:
                raise ValueError("unexpected status change")
            if s["closed"]:
                if sha(proof) != old["proof_sha256"]:
                    raise ValueError("original-input proof changed")
                s["proof_sha256"] = sha(proof)
                s["replay"] = isolated(checker, src, proof)
            if i == 0:
                row["search"] = s
            else:
                row.setdefault("repeats", []).append(s)
        if old["passed"] or row["search"]["passed"]:
            print(gbd, row["previous"], row["search"]["passed"], row["search"]["steps"], flush=True)
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("solver", "study", "folder", "output"):
        p.add_argument(arg, type=Path)
    opt = p.parse_args()
    result = run(opt.solver.resolve(), opt.study, opt.folder)
    with opt.output.open("x") as f:
        print(json.dumps(result, indent=2), file=f)
