"""Run the offline comparisons on the three previously identified misses."""
from hashlib import sha256
import json
from pathlib import Path
import sys

from np.benchmarks.atlas08.panel import cnf
from np.benchmarks.atlas36 import audit
from np.native_sat.build import sha
from .probe import KEYS, probe

HERE = Path(__file__).resolve().parent


def sources():
    cases = {}
    for name in ("atlas38/inputs", "atlas35/inputs1"):
        for case in json.loads((HERE.parent / (name+".json")).read_bytes())["instances"]:
            key = case["gbd"][:8]
            if key in KEYS:
                cases[key] = case
    for key in KEYS:
        case = cases[key]
        path = cnf(case["gbd"])
        audit.require(sha(path) == case["sha256"], "CNF drift")
        n, k = map(int, case["filename"].split(".")[0].split("-")[2::2])
        adj = audit.graph(audit.clauses(path, case), n, k)
        text = f"{n} {k}\n"+"".join(f"{i} {j}\n" for i,l in adj.items() for j in sorted(l) if i<j)
        yield key, case, path, text.encode()


def main():
    exe = Path(sys.argv[1]).resolve(strict=True)
    records = []
    for key, case, _, raw in sources():
        for split in (True, False) if key != "a917b02a" else (False,):
            for clique in (False, True):
                stats, trees = probe(exe, raw, 100000, clique, split)
                print(key, stats, flush=True)
                records.append(dict(gbd=case["gbd"], sha256=case["sha256"],
                                    graph=sha256(raw).hexdigest(), **stats,
                                    components=[dict(size=len(t["vertices"]), lower=len(t["lower"]),
                                                     upper=t["slots"], leaves=(len(t["preorder"])+1)//2)
                                                for t in trees]))
    with Path("probe.json").open("x") as f:
        print(json.dumps(records, indent=2), file=f)


if __name__ == "__main__":
    main()
