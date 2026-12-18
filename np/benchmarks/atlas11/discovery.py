"""Run automatic discovery in isolation. Keep eligibility and reason separate."""
from pathlib import Path
import json
import subprocess
import tempfile
import time

from np.benchmarks.atlas08.panel import cnf
from np.benchmarks.atlas10.report import read, records, solved
from np.native_sat.rewrite import run


def panel():
    hits={r["gbd"] for r in records() if solved(r)}
    return [c for i in [0,1] for c in read(f"inputs{i}.json")["instances"] if c["gbd"] not in hits]


def measure(c):
    path=cnf(c["gbd"])
    _,eligible=run.screen(path)
    r=dict(family=c["family"],gbd=c["gbd"],n=c["n"],m=c["m"],eligible=eligible)
    if not eligible:
        return r
    with tempfile.TemporaryDirectory() as tmp:
        output=Path(tmp)/"trial"
        start=time.monotonic()
        try:
            subprocess.run([run.BINARY,"adaptive","lrat",path,output,"0","0"],timeout=4,check=True)
        except subprocess.TimeoutExpired:
            return dict(r,timeout=True)
        r.update(seconds=time.monotonic()-start)
        if (output/"ir").exists():
            r["ir"]=dict(zip(("nodes","visited_clauses","fuel_left","blocks"),
                             map(int,(output/"ir").read_text().split()),strict=True))
        if (output/"ready").exists():
            r["plan"]=list(map(int,(output/"ready").read_text().split()))
    return r


if __name__=="__main__":
    print(json.dumps(list(map(measure,panel())),indent=2))
