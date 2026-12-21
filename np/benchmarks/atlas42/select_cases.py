"""Paired graph and combinatorial transfer panel, selected on metadata only."""
from hashlib import sha256
import json
from pathlib import Path
import sys
from unittest.mock import patch

from np.benchmarks.atlas35 import select_cases as base

HERE = Path(__file__).resolve().parent
LABELS = (
    "independent-set-reconfiguration", "coloring", "coloring-clique",
    "coloring-mycielski-graph", "maxsat-optimum", "set-covering",
    "graph-isomorphism", "hamiltonian-cycle", "subgraph-isomorphism",
    "mutilated-chessboard", "pigeon-hole", "scheduling", "register-allocation",
    "school-timetabling", "tseitin-formulas", "sudoku",
)


def rank(c):
    return sha256(("atlas35-paired-graph-v1/"+c["gbd"]).encode()).hexdigest()


def select(paths):
    locks = base.prior()+[base.HERE/"inputs0.json",base.HERE/"inputs1.json",
                          HERE.parent/"atlas38/inputs.json"]
    with patch.object(base, "prior", return_value=locks), patch.object(base, "rank", rank), \
         patch.object(base, "FOCUS", {f: 2 for f in LABELS}):
        # The study 35 routine returns its broad draw and a per-family
        # supplement. Recombine before taking the first two in each label.
        pool = base.select(paths)
        retired = base.retired()
    ordered = sorted(pool["instances"], key=rank)
    rows = []
    for family in LABELS:
        pair = [r for r in ordered if r["family"]==family][:2]
        if len(pair)!=2:
            raise ValueError(family)
        for r in pair:
            r.pop("stratum")
            rows.append(r)
    return dict(sources=pool["sources"], excluded_locks=pool["excluded_locks"],
                instances=sorted(rows,key=rank)),retired


if __name__=="__main__":
    selection, old = select(list(map(Path,sys.argv[1:])))
    for name,value in [("selection",selection),("retired",old)]:
        with (HERE/f"{name}.json").open("x",newline="\n") as f:
            print(json.dumps(value,indent=2),file=f)
