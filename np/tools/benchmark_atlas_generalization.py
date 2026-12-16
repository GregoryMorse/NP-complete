"""Run signed relabelings as robustness controls, then fresh noisy systems."""
from collections import Counter
import hashlib
from io import StringIO
import json
from pathlib import Path
import tempfile

from np.competitive_sat import read_dimacs, write_dimacs
from np.native_sat.bench import executable, run, summary
from np.native_sat.build import EXE, WORK, sha
from np.native_sat.public import cases
from np.optimality.memory import limit_memory, peak_memory
from np.testing.solver_cases import disguise, noisy_parities


def challenges():
    # The first group is a robustness check only. No new problem content.
    for family, name, data in cases("satlib"):
        if family in ("satlib/parity", "satlib/pigeon-hole") or name in {
                "flat75-" + str(i) + ".cnf" for i in range(1,6)}:
            p = read_dimacs(data.decode("ascii").splitlines())
            yield "renamed/" + family.split("/")[-1], name, disguise(p, 7401), 0
    for split, first in (("development", 7401), ("holdout", 9101)):
        for width, noise in ((16, 3), (32, 7), (40, 9)):
            for seed in range(first, first+6):
                yield f"{split}/{width}", str(seed), noisy_parities(width, noise, seed), seed


def main():
    report = dict(memory=limit_memory(1800), timeout=2, rename_seed=7401, records=[],
                  sha256={path.name:sha(path) for path in (executable("atlas"), executable("cadical"),
                          WORK/("drat-trim"+EXE),Path(__file__),Path(__file__).parents[1]/"testing/solver_cases.py")})
    paths = Counter()
    for family,name,p,seed in challenges():
        stream = StringIO()
        write_dimacs(stream,p)
        data = stream.getvalue().encode("ascii")
        case = dict(family=family, name=name, seed=seed, sha256=hashlib.sha256(data).hexdigest(),
                    variables=p.nvars, clauses=len(p.clauses), runs={})
        engines = ["atlas"]
        if not family.startswith("renamed/"):
            engines.append("cadical")
            if seed % 2:
                engines.reverse()
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            src = Path(tmp)/"input.cnf"
            src.write_bytes(data)
            for engine in engines:
                result = run(engine,src,data,Path(tmp)/(engine+".drat"),report["timeout"],seed)
                want = "UNSATISFIABLE" if family == "renamed/pigeon-hole" else "SATISFIABLE"
                if result["status"] not in (want,"TIMEOUT","UNKNOWN"):
                    raise RuntimeError(f"wrong verdict on {family}/{name}")
                case["runs"][engine] = result
                if engine=="atlas":
                    paths[family,result.get("stats",{}).get("path","miss")] += 1
        report["records"].append(case)
    report.update(peak_bytes=peak_memory(),summary=summary(report["records"]))
    dest = Path(__file__).parents[1]/"results/atlas-sat-robustness.json"
    dest.write_text(json.dumps(report,indent=2)+"\n", encoding="utf-8",newline="\n")
    print(paths,report["summary"])


if __name__ == "__main__":
    main()
