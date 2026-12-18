"""Retired 0.4 diagnostic set, selected by family before running the rewrites."""
import json
from pathlib import Path

from np.benchmarks.blind25.data import fetch

HERE = Path(__file__).resolve().parent
FAMILIES = """
coloring-mycielski-graph fpga-routing generic-csp grandtour-puzzle hgen
hidoku maximum-constraint-partition mutilated-chessboard ordering-principle-xor
pigeon-hole purdom-instances quasigroup-completion random-csp reg-n
relativized-pigeon-hole set-covering subgraph-isomorphism subset-cardinality
tournament waerden
""".split()


def cases():
    index = json.loads((HERE.parent/"atlas04"/"inputs.json").read_bytes())
    rows = {r["family"]: r for r in index["instances"]}
    return [dict(rows[k]) for k in FAMILIES]


if __name__ == "__main__":
    for row in cases():
        print(row.pop("family"), row.pop("result"), flush=True)
        fetch(row["gbd"], row, True)
