"""Post-panel comparison on the same remapped clause sequence and ID range."""
from collections import Counter
import json
from pathlib import Path
import subprocess
import tempfile
from time import perf_counter

from np.benchmarks.blind25.data import WORK, cnf
from np.native_sat.bench import verify_lrat
from np.native_sat.build import sha
from np.native_sat.rewrite.run import BINARY, metadata
from np.native_sat.route import attempt

FAMILY = "clique-formulas"


def body(path):
    for line in path.read_text().splitlines():
        if line.startswith(("c","p")):
            continue
        *row, end = map(int,line.split())
        if end or 0 in row:
            raise ValueError("expected one clause per line")
        yield row


def strip(src, root):
    """Match the exact multiset of transported originals inside the backend CNF."""
    data, mapping = metadata(root)
    def remap(l):
        x = mapping.get(abs(l),abs(l))
        return x if l>0 else -x
    left = Counter(tuple(sorted(map(remap,c))) for c in body(src))
    target, ids = root/"rewrite.cnf", root/"ids"
    m, high, *live = map(int,ids.read_text().split())
    keep, remove, lines = [], [], []
    for i,c in zip(live,body(target),strict=True):
        key = tuple(sorted(c))
        if left[key]:
            keep.append(i)
            lines.append(" ".join(map(str,c))+" 0\n")
            left[key] -= 1
        else:
            remove.append(i)
    if any(left.values()) or len(keep)!=data["m"] or len(remove)!=m-data["m"]:
        raise ValueError("remapping changed")
    target.write_text(f"p cnf {data['variables']} {len(keep)}\n"+"".join(lines))
    ids.write_text(f"{len(keep)} {high}\n"+"".join(f"{i}\n" for i in keep))
    with (root/"prefix").open("a") as out:
        print(high,"d",*remove,0,file=out)


def measure(case, digest):
    src = cnf(case["gbd"])
    if sha(src)!=case["sha256"]:
        raise ValueError("input changed")
    for seed in range(3):
        for ordered in ((True,False) if seed%2==0 else (False,True)):
            with tempfile.TemporaryDirectory(dir=WORK) as tmp:
                root = Path(tmp)/"candidate"
                subprocess.run([BINARY,"adaptive","lrat",src,root],check=True,timeout=10)
                if not ordered:
                    strip(src,root)
                job = root/"backend"
                job.mkdir()
                target = root/"rewrite.cnf"
                row = dict(seed=seed,ordered=ordered,cnf=sha(target),prefix=sha(root/"prefix"),
                           prefix_bytes=(root/"prefix").stat().st_size)
                start = perf_counter()
                status,end,_ = attempt("cadical",target,job,start+10,seed)
                row.update(status=status,seconds=end-start)
                if status=="UNSAT":
                    subprocess.run([BINARY,"join",root],check=True,timeout=30)
                    trace = root/"prefix"
                    verify_lrat(src,trace,timeout=120)
                    row["sha256"] = sha(trace)
                    if ordered and seed==0 and row["sha256"]!=digest:
                        raise ValueError("different proof from panel")
                elif status!="TIMEOUT":
                    raise RuntimeError(status)
                yield row


if __name__=="__main__":
    case = next(r for r in json.loads((WORK/"inputs1.json").read_bytes())["instances"]
                if r["family"]==FAMILY)
    ref = next(r for r in json.loads((WORK/"results1.json").read_bytes())["records"]
               if r["family"]==FAMILY and r["engine"]=="atlas")
    print(json.dumps(list(measure(case,ref["sha256"])),indent=2))
