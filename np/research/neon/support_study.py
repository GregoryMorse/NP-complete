"""Measure RR132 routing and unary extraction on the retired RR131 inputs."""
import argparse
import json
from pathlib import Path
import platform

from np.research.neon.support_census import CAP, HERE, REFERENCE, cnf, inputs, isolated, sha


def run(solver, folder):
    prior = HERE/"support_census.json"
    old = {r["gbd"]: r for r in json.loads(prior.read_bytes())["records"]}
    checker = REFERENCE/"lrat-check"
    sources = ("support.cpp", "../../native_sat/support_engine.hpp", "../../native_sat/support_lift.hpp", "support_study.py",
               "support_census.py", "support_cdcl.py")
    report = dict(cap=CAP, solver=sha(solver), checker=sha(checker), linux=platform.release(),
                  prior=sha(prior), sources={p: sha(HERE/p) for p in sources}, records=[])
    folder.mkdir()
    for suite, x, digest in inputs():
        gbd = x["gbd"]
        src = cnf(gbd)
        if sha(src) != digest or digest != old[gbd]["sha256"]:
            raise ValueError(f"input mismatch {gbd}")
        row = dict(gbd=gbd, suite=suite, family=x["family"], sha256=digest)
        report["records"].append(row)
        modes = ["auto"] if old[gbd]["mode"] != "scan" else ["gate"]
        if modes == ["auto"]:
            modes.append("units")
            if old[gbd]["search"]["truncated"]:
                modes.append("priority")
        for mode in modes:
            proof = folder/f"{gbd}-{mode}.lrat"
            s = row[mode] = isolated(solver, src, proof, mode)
            if mode in ("units", "priority") and (s["pairs"] or s["calls"] or s["width"] > 1):
                raise ValueError("unary stage leaked search")
            if s["steps"]:
                s.update(proof_sha256=sha(proof), proof_bytes=proof.stat().st_size)
                if s["closed"]:
                    s["replay"] = isolated(checker, src, proof)
                else:
                    meta = isolated("prefix", src, proof)
                    if any(meta[k] != s[k] for k in ("units", "pairs", "steps", "closed")):
                        raise ValueError(f"prefix mismatch {gbd}")
                    s["prefix_replay"] = meta
            if s["closed"]:
                s["repeats"] = []
                for i in range(2):
                    extra = folder/f"{gbd}-{mode}-{i}.lrat"
                    stats = isolated(solver, src, extra, mode)
                    if not stats["closed"] or sha(extra) != s["proof_sha256"]:
                        raise ValueError("refutation changed")
                    stats["replay"] = isolated(checker, src, extra)
                    s["repeats"].append(stats)
        print(gbd[:8], x["family"], *(row[m]["steps"] for m in modes), flush=True)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", type=Path)
    parser.add_argument("folder", type=Path)
    parser.add_argument("output", type=Path)
    opt = parser.parse_args()
    result = run(opt.solver.resolve(), opt.folder)
    with opt.output.open("x") as f:
        print(json.dumps(result, indent=2), file=f)
