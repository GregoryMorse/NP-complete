"""Post-hoc control. Run from 31d436e with this module copied in.

Pass a shard number and the path to the completed Atlas 1.0 np directory
with its cached inputs. Select precisely the six verified structural cases.
"""
import json
from pathlib import Path
import sys
import tempfile

from np.benchmarks.atlas08 import run as base


def compare(shard, root):
    root = Path(root).resolve()
    work = root/"tmp/blind25"
    scores = json.loads((work/f"results10-{shard}.json").read_bytes())["records"]
    panel = root/"benchmarks/atlas10"
    inputs = {x["gbd"]:x for x in json.loads((panel/f"inputs{shard}.json").read_bytes())["instances"]}
    engines = {k:base.sha(p) for k,p in [("front",base.route.FRONT),("rewrite",base.rewrite.BINARY),
                                        ("cadical",base.route.BINARIES["cadical"]),("checker",base.checker(True))]}
    records = []
    for r in scores:
        if r["engine"]!="atlas" or r["stage"] not in ("front","applied") or r["status"] not in ("SAT","UNSAT"):
            continue
        g = r["gbd"]
        src = work/base.cnf(g).relative_to(base.WORK)
        if base.sha(src)!=inputs[g]["sha256"]:
            raise ValueError("input changed")
        with tempfile.TemporaryDirectory() as tmp:
            row = base.rewrite.solve(src,Path(tmp)/"trial","auto","cadical",seconds=3,check_seconds=30)
        records.append(dict(gbd=g,family=r["family"],result=row))
        print(r["family"],row["stage"],row.get("path"),row["status"],row.get("sha256")==r["sha256"])
    return dict(revision="31d436e",binaries=engines,shard=shard,records=records)


if __name__=="__main__":
    shard = int(sys.argv[1])
    result = compare(shard,sys.argv[2])
    with Path(f"previous{shard}.json").open("x") as f:
        print(json.dumps(result,indent=2),file=f)
