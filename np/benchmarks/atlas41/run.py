"""Recheck the 64 frozen controls and the public ZC-512 obstruction."""
import json
from hashlib import sha256
from pathlib import Path
from random import Random
import tempfile
import subprocess
from time import perf_counter

from np.benchmarks.atlas36.audit import certify, graph, maximal
from np.benchmarks.atlas39.regression import (
    NEW as OLD, CONTROL, CHECKER, WORK, clauses, cnf, replay, get, route, sha, trial,
)
from np.benchmarks.atlas40.generate import cases, graph as synthetic, FAMILIES
from np.tests.test_native_fold import sinz
from np.tests.test_native_frontend import encode

HERE = Path(__file__).resolve().parent
NEW = "409f61d5f8eb8db90e4ef4376535f443aa76544090d8853cae51f3f9d69b1d38"


def engines():
    prior = Path("prior-front").resolve(strict=True)
    for path, digest in [(prior,OLD),(route.FRONT,NEW),(Path(route.__file__),CONTROL),
                         (WORK/"lrat-check",CHECKER)]:
        if sha(path)!=digest:
            raise ValueError(f"executable or controller drift in {path}")
    return {"34":prior, "35":route.FRONT}


def zc():
    root = HERE.parent
    case, = [c for c in json.loads((root/"atlas35/inputs1.json").read_bytes())["instances"]
             if c["gbd"].startswith("a917b02a")]
    if get(dict(gbd=case["gbd"]))["sha256"]!=case["sha256"]:
        raise ValueError("source changed")
    src = cnf(case["gbd"])
    adj = graph(clauses(src,case),512,67)
    sets = maximal(adj)
    old = json.loads((root/"atlas36/audit.json").read_bytes())["a917b02a"]
    bound = certify(adj,sets,67,old["witness"])
    w,b = bound["weight"],bound["max_clique_weight"]
    peak = max(old["witness"]["weights"])
    if w<67*b:
        raise ValueError("dual does not rule out every fold")
    table = []
    for d in range(1,5):
        h = d*67-1
        table.append(dict(d=d, minimum=(d*w+b-1)//b, allowed=h,
                          min_negative_depth=(d*w-h*b+d*peak-1)//(d*peak)))
    return case,src,dict(**bound,peak=peak,maximal=len(sets),bounds=table)


def direct(src,case,seen):
    # A short proof can finish before a buffered readline of the
    # marker. Read marker and stats together in this untimed diagnostic.
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        proof = Path(tmp)/"proof"
        start = perf_counter()
        proc = subprocess.run([route.FRONT,"--lrat",src,proof],capture_output=True,timeout=8)
        out = dict(seconds=perf_counter()-start, code=proc.returncode)
        lines = proc.stdout.decode().splitlines()
        marker = lines.count("c proof-ready")
        if not proc.returncode and not marker and proof.stat().st_size==0:
            return out
        if proc.returncode!=20 or marker!=1 or case["result"]!="unsat":
            raise ValueError((proc.returncode,lines,proc.stderr))
        row, = [l.split()[1:] for l in lines if l.startswith("c path ")]
        fields = dict(zip(row[::2],row[1::2],strict=True))
        out.update(path=fields["path"],size=proof.stat().st_size)
        for key in ("layout_us","cover_us","rank_fold","rank_leaves","rank_roles",
                    "join_steps","rank","inputs","columns","proof_steps"):
            out[key] = int(fields[key])
        route.verify_lrat(src,proof,timeout=120)
        digest = sha(proof)
        out.update(sha256=digest)
        if digest not in seen:
            seen[digest] = replay(src,case,proof)
        return out


def main():
    binaries = engines()
    lock = HERE.parent/"atlas40/graphs40.json"
    frozen = json.loads(lock.read_bytes())["instances"]
    pool = list(cases())
    if [c for c,_ in pool]!=frozen:
        raise ValueError("graph generator drift")
    seen = {}
    out = dict(prior=OLD, front=NEW, checker=CHECKER, controller=CONTROL,
               manifest=sha(lock), trials=[], direct=[], replay=seen)
    rng = Random(350192)
    rng.shuffle(pool)

    def paired(case,path):
        if sha(path)!=case["sha256"]:
            raise ValueError("input drift")
        arms = list(binaries)
        rng.shuffle(arms)
        for arm in arms:
            out["trials"].append(trial(path,case,arm,binaries[arm],seen))

    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        path = Path(tmp)/"input.cnf"
        for c,raw in pool:
            path.write_bytes(raw)
            paired(c,path)
            if c["family"]=="line" and c["result"]=="unsat":
                out["direct"].append(dict(gbd=c["gbd"], **direct(path,c,seen)))
        # Re-encode precisely the same independent-set decisions as
        # triangular omission counters. Keep status and witness unchanged.
        out["sinz"] = []
        for i,c in enumerate(frozen):
            seed,n,edges = synthetic(FAMILIES[i//8], (i//2)%4)
            if (seed,n)!=(c["seed"],c["vertices"]):
                raise ValueError("unexpected generator order")
            size,rows = sinz(n,c["k"],edges,True,True)
            if c["result"]=="sat":
                on = set(c["best"])
                limit = n-c["k"]
                for pos in range(1,n):
                    total = sum(v not in on for v in range(1,pos+1))
                    on.update(n+(pos-1)*limit+j for j in range(1,total+1))
                if not all(any((abs(x) in on)==(x>0) for x in row) for row in rows):
                    raise ValueError("invalid Sinz witness")
            raw = encode(size,rows,seed=seed)
            digest = sha256(raw).hexdigest()
            variant = dict(c, n=size,m=len(rows),gbd="sinz-"+digest[:32],sha256=digest)
            path.write_bytes(raw)
            out["sinz"].append(variant)
            paired(variant,path)
    c,path,out["zc"] = zc()
    paired(c,path)
    out["direct"].append(dict(gbd=c["gbd"], **direct(path,c,seen)))
    with Path("results41.json").open("x") as f:
        print(json.dumps(out,indent=2),file=f)


if __name__=="__main__":
    main()
