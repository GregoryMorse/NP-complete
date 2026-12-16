"""Checked structural controls for Atlas 0.2. Optional replay uses the public SATLIB cache."""
import argparse
import hashlib
from io import StringIO
import json
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from np.competitive_sat import write_dimacs
from np.model import CNF
from np.native_sat.bench import checker, executable, run, summary
from np.native_sat.build import HERE, WORK, sha
from np.optimality.memory import limit_memory, peak_memory
from np.testing.solver_cases import assignment, disguise, noisy_parities
from np.testing.structure_cases import cubic, unary_case, union


def cases():
    for k in (3, 8, 10, 13, 20, 30, 50):
        for sparse in (False, True) if 8 <= k <= 20 else (False,):
            domains = [tuple(x for x in range(k) if not sparse or (x+i) % k) for i in range(k+1)]
            kind = "sparse" if sparse else "full"
            yield f"hall/{kind}", str(k), disguise(assignment(domains), 42), False, ["atlas"], 15, 42
    for n in (10, 100, 500, 2000, 10000):
        yield "parity/odd", str(n), cubic(n, 29), False, ["atlas"], 5, 29
    for n in (10, 20, 30):
        yield "parity/even", str(n), cubic(n, 29, odd=False), True, ["atlas"], 5, 29
    for seed in range(16201, 16207):
        for enc in ("ripple", "sinz", "totalizer"):
            p = noisy_parities(24, 4, seed) if enc == "ripple" else unary_case(24, 4, seed, enc)
            yield "counter/"+enc, str(seed), p, True, ["cadical", "atlas"], 2, seed
        # The clause in the other component blocks the all-false completion
        # of its variables. This isolates the optional fallback phase hints.
        p = union(unary_case(24, 4, seed, "totalizer"), CNF(2, ((1, 2),)))
        yield "residual/phases", str(seed), p, True, ["atlas", "phase"], 2, seed
        p = union(*(unary_case(16, 1, seed+j, "sinz") for j in range(5)))
        yield "components/5x16", str(seed), p, True, ["atlas"], 2, seed
        p = unary_case(24, 3, seed, "sinz", unused=4)
        yield "components/unused", str(seed), p, True, ["atlas"], 2, seed
        p = union(p, CNF(1, ((1,), (-1,))))
        yield "components/contradiction", str(seed), p, False, ["phase"], 2, seed


def replay():
    from np.tools.benchmark_atlas_generalization import challenges
    for family, name, p, seed in challenges():
        yield "replay/"+family, name, p, family != "renamed/pigeon-hole", ["atlas"], 2, seed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--replay", action="store_true", help="also replay the 76 original robustness inputs")
    opt = parser.parse_args()
    recordings = []
    paths = (executable("atlas"), executable("cadical"), checker(True), Path(__file__),
             HERE.parent/"testing/structure_cases.py", HERE.parent/"testing/solver_cases.py")
    if opt.replay:
        paths += (HERE.parent/"tools/benchmark_atlas_generalization.py",)
    report = dict(memory=limit_memory(1800), proof_format="LRAT", order_seed=9,
                  sha256={p.name: sha(p) for p in paths}, records=recordings)
    rng = Random(9)
    from itertools import chain
    for family, name, p, sat, engines, limit, seed in chain(cases(), replay() if opt.replay else ()):
        text = StringIO()
        write_dimacs(text, p)
        data = text.getvalue().encode("ascii")
        case = dict(family=family, name=name, seed=seed, n=p.nvars, m=len(p.clauses), timeout=limit,
                    sha256=hashlib.sha256(data).hexdigest(), runs={})
        rng.shuffle(engines)
        with TemporaryDirectory(dir=WORK) as tmp:
            src = Path(tmp)/"input.cnf"
            src.write_bytes(data)
            for engine in engines:
                proof = Path(tmp)/(engine+".lrat")
                r = run(engine, src, data, proof, limit, seed, lrat=True)
                if r["status"] not in ("SATISFIABLE" if sat else "UNSATISFIABLE", "TIMEOUT", "UNKNOWN"):
                    raise RuntimeError(f"wrong answer on {family}/{name}")
                case["runs"][engine] = r
        recordings.append(case)
    if any(sha(p) != report["sha256"][p.name] for p in paths):
        raise RuntimeError("artifact changed during run")
    report.update(peak_bytes=peak_memory(), summary=summary(recordings))
    opt.out.parent.mkdir(parents=True, exist_ok=True)
    opt.out.write_text(json.dumps(report,indent=2)+"\n", encoding="utf-8", newline="\n")
    for group, result in report["summary"].items():
        if group.count("/") == 2 or group == "replay/atlas":
            print(group, result)


if __name__ == "__main__":
    main()
