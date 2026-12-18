"""Reproduce the separate eight-case development run. Timings are host-specific."""
from pathlib import Path
import json
import tempfile

from np.benchmarks.atlas08 import run as base
from np.benchmarks.atlas08.panel import cases, get
from .cover import replay

FAMILIES = {"linear-equations", "equivalence-chain-principle", "clique-formulas",
            "graph-coloring", "lights-out", "xor-shifting", "sudoku-php", "or_randxor"}


def main():
    rows = []
    for r in cases(0)+cases(1):
        if r["family"] not in FAMILIES:
            continue
        c = get(r)
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/"run"
            src = base.cnf(r["gbd"])
            score = base.rewrite.solve(src,out,"auto","cadical",seconds=2,check_seconds=30)
            rows.append(dict(input=c,score=score))
            print(c["family"],score.get("path"),score["status"],score["seconds"],flush=True)
            if score.get("path")=="cover":
                print(json.dumps(replay(src,out/"proof"),indent=2))
    with Path("retired-replay.json").open("x") as f:
        print(json.dumps(rows,indent=2),file=f)


if __name__=="__main__":
    main()
