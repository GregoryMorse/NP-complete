"""Bounded diagnostics on retired files and a synthetic large pair-action control."""
from hashlib import file_digest
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from time import perf_counter

HERE=Path(__file__).resolve().parent
LABELS={"sorting-networks","allowable-seqence"}


def retired():
    for version in (11,12):
        for shard in (0,1):
            path=HERE.parent/f"atlas{version}"/f"inputs{shard}.json"
            for c in json.loads(path.read_bytes())["instances"]:
                if c["family"] in LABELS:
                    yield c


def sha(path):
    with path.open("rb") as f:
        return file_digest(f,"sha256").hexdigest()


def measure(cmd, job, code=0):
    rss=job/"rss"
    t=perf_counter()
    p=subprocess.run(["/usr/bin/time","-q","-o",rss,"-f","%M",*cmd],
                     capture_output=True,text=True,timeout=60)
    if p.returncode!=code:
        raise RuntimeError(p.stderr or p.stdout[-500:])
    return {"seconds":perf_counter()-t,"peak_kib":int(rss.read_text())},p.stdout


def probe(front,src,job):
    dst=job/"out"
    data,_=measure([front,"pairs","lrat",src,dst],job)
    count,slots,micros=map(int,(dst/"index").read_text().split())
    data.update(literals=count,slots=slots,index_us=micros,applied=(dst/"stats").exists())
    if data["applied"]:
        info=list(map(int,(dst/"stats").read_text().splitlines()[0].split()))
        data.update(zip("n m variables clauses moves touched additions ties".split(),info,strict=True))
    return data


def fixture(src,poison):
    # The first fifteen variables encode a two-colouring of K6
    # without monochromatic triangles. Independent binary padding
    # crosses both the old literal limit and the old proof-join limit.
    edge={e:i+1 for i,e in enumerate(combinations(range(6),2))}
    pad=2001
    with src.open("w",encoding="ascii",newline="\n") as f:
        print("p cnf",15+pad,40+pad*(pad-1)//2+int(poison),file=f)
        for i,j,k in combinations(range(6),3):
            for sign in (-1,1):
                print(sign*edge[i,j],sign*edge[i,k],sign*edge[j,k],0,file=f)
        for i,j in combinations(range(16,16+pad),2):
            f.write(f"{i} {j} 0\n")
        if poison:
            # One last clause distinguishes an endpoint pair. Every
            # proposed full tail action must fail the exact image check.
            print("1 16 0",file=f)


def control(front,solver,checker,poison):
    with tempfile.TemporaryDirectory() as work:
        job=Path(work)
        src=job/"control.cnf"
        fixture(src,poison)
        dst=job/"out"
        data=probe(front,src,job)
        data.update(perturbed=poison,source=sha(src))
        if data["applied"]==poison:
            raise ValueError("unexpected control decision")
        if poison:
            if (dst/"ready").exists() or (dst/"prefix").stat().st_size:
                raise ValueError("partial result")
            return data
        (dst/"backend").mkdir()
        data["solve"],_=measure([solver,"-q","--lrat","--no-binary",dst/"rewrite.cnf",
                                  dst/"backend"/"proof"],job,20)
        data["join"],_=measure([front,"join",dst],job)
        data["check"],answer=measure([checker,src,dst/"prefix"],job)
        if "c VERIFIED" not in answer.splitlines():
            raise ValueError(answer[-500:])
        data.update(proof=sha(dst/"prefix"),proof_bytes=(dst/"prefix").stat().st_size)
        return data


def main(front,solver,checker,cache):
    records=[]
    for c in retired():
        src=cache/(c["gbd"]+".cnf")
        if not src.is_file():
            src=cache/(c["gbd"][:8]+".cnf")
        if sha(src)!=c["sha256"]:
            raise ValueError("input mismatch")
        with tempfile.TemporaryDirectory() as work:
            records.append(dict(gbd=c["gbd"],**probe(front,src,Path(work))))
    tests=[control(front,solver,checker,p) for p in (False,True)]
    print(json.dumps(dict(rewrite=sha(front),cadical=sha(solver),checker=sha(checker),
                          records=records,controls=tests),indent=2))


if __name__=="__main__":
    main(*(Path(p).resolve(strict=True) for p in sys.argv[1:]))
