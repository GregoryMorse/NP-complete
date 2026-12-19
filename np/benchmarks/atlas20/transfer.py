"""Freeze and evaluate the remaining public interval-matching submissions.

Run in an empty Linux scratch tree. Each arm gets its own child process,
proof directory, CPU and memory scope. Only the two frontends differ.
"""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import time
import sys
import tempfile
from threading import Timer
from time import perf_counter as clock
from urllib.request import urlopen

from np.benchmarks.atlas04.panel import Table
from np.benchmarks.atlas08.panel import get
from np.native_sat import route
from .probes import BIN, CASES, HERE, base, sha

URL = "https://benchmark-database.de/?context=cnf&family=interval-matching"
META = "f8c0103b9308d932b8b3644f78412cbd8d41f7e347ac8c643af80bf198494554"
PLAN = Path("transferplan.json")
LOCK = Path("transferinputs.json")
FRONTS = {"atlas13":Path("old/bin/atlas-front"), "atlas20":BIN["front"]}
ENGINES = ("cadical","kissat","ae")
CAP, CHECK, MEMORY = 300, 600, 4_000_000_000
BLOCK = 64 << 20


def plan():
    meta = Path("interval.html")
    if not meta.exists():
        with urlopen(URL,timeout=60) as f:
            meta.write_bytes(f.read(8_000_000))
    if sha(meta)!=META:
        raise ValueError("metadata changed")
    t = Table()
    t.feed(meta.read_text())
    known = [c for c in CASES.values() if c["family"]=="interval-matching"]
    keep = []
    for g,h,f,_,result,*_,name,track in t.rows:
        if f!="interval-matching" or len(g)!=32 or len(h)!=32:
            raise ValueError("family mismatch")
        if any(g==c["gbd"] or h==c["isohash"] for c in known):
            continue
        if track!="submissions_2023":
            raise ValueError("unexpected submission")
        keep.append(dict(gbd=g,isohash=h,family=f,filename=name,result=result))
    if len(known)!=20 or len(t.rows)!=23 or len({c["isohash"] for c in keep})!=len(keep):
        raise ValueError("population changed")
    if len(keep)!=3:
        raise ValueError("expected three cases")
    frozen = json.loads((HERE/"long_freeze.json").read_bytes())["binaries"]
    for file in [FRONTS["atlas13"], *(BIN[k] for k in (*ENGINES,"lrat","drat"))]:
        if sha(file)!=frozen[file.name]:
            raise ValueError(file)
    if sha(FRONTS["atlas20"])!="ee409dea4d724cd6aca9c868bc2205f8223e73cc833eddfb8271740392b3ee54":
        raise ValueError("frontend drift")
    binaries = {k:sha(path) for k,path in {**BIN,**FRONTS,"decoder":Path("decode")}.items()}
    return dict(old="567bce8",current="8ea79ad",url=URL,metadata=META,binaries=binaries,runner=sha(Path(__file__)),
                instances=keep,front_ms=1000,seconds=CAP,check_seconds=CHECK,
                bytes=MEMORY,advice_bytes=BLOCK,seed=0,backends=ENGINES,
                scope="front only, then untouched binary fallback. No rewrites or live probes.")


def lock():
    if json.loads(PLAN.read_bytes())!=json.loads(json.dumps(plan())):
        raise ValueError("freeze changed")
    return dict(plan=sha(PLAN),instances=[get(c) for c in json.loads(PLAN.read_bytes())["instances"]])


def advise(proc, path, stats):
    """Only solver-owned proof blocks. The last partial block stays resident."""
    offset = 0
    while proc.poll() is None:
        if path.exists():
            end = path.stat().st_size // BLOCK * BLOCK
            if end>offset:
                with path.open("r+b",buffering=0) as f:
                    os.fdatasync(f.fileno())
                    os.posix_fadvise(f.fileno(),offset,end-offset,os.POSIX_FADV_DONTNEED)
                offset=end
        time.sleep(0.02)
    stats["advised"]=offset


def solve(item, release, engine, d):
    src = base.cnf(item["gbd"])
    route.BINARIES["front"]=FRONTS[release]  # dedicated worker
    first = clock()
    status, end, details = route.attempt("front",src,d,first+1.,0)
    used = status in ("SAT","UNSAT")
    stats = dict(front_s=end-first,front_status=status,details=details,advised=0)
    if not used:
        d=d/"cdcl"
        d.mkdir()
        flags = ["-q","--lrat","--modelalllits"] if engine=="cadical" else []
        with (d/"answer").open("xb") as out,(d/"err").open("xb") as err:
            with subprocess.Popen([BIN[engine],*flags,"--seed=0",src,d/"proof"],stdout=out,stderr=err) as p:
                timer=Timer(max(0.,first+CAP-clock()),p.kill)
                timer.start()
                try:
                    advise(p,d/"proof",stats)
                    code=p.wait()
                finally:
                    timer.cancel()
                    timer.join()
        end=clock()
        status={10:"SAT",20:"UNSAT"}.get(code,"ERROR")
        if end-first>CAP or code==-9:
            status="TIMEOUT" if end-first>=CAP else "KILLED"
        if status in ("SAT","UNSAT"):
            tags=[s.strip() for s in (d/"answer").read_bytes().splitlines() if s.startswith(b"s ")]
            if tags!=[("s "+status+"ISFIABLE").encode()]:
                raise ValueError(tags)
    stats.update(solve_s=end-first,status=status,verified=False)
    proof=d/"proof"
    if proof.exists():
        stats["proof_bytes"]=proof.stat().st_size
    start=clock()
    if status=="SAT":
        with src.open("rb") as f, (d/"answer").open() as out:
            route.verify_model(f,(s.rstrip() for s in out))
        stats.update(verified=True,model_sha256=sha(d/"answer"))
    elif status=="UNSAT":
        lrat=used or engine=="cadical"
        path=proof
        if not used and lrat:
            path=d/"text.lrat"
            with proof.open("rb") as f,path.open("xb") as out:
                subprocess.run(["./decode",str(item["m"])],stdin=f,stdout=out,timeout=CHECK,check=True)
            stats["decode_s"]=clock()-start
        check=[base.checker(lrat),src,path]+([] if lrat else ["-i"])
        try:
            p=subprocess.run(check,capture_output=True,timeout=max(0.01,CHECK-(clock()-start)))
            tag=b"c VERIFIED" if lrat else b"s VERIFIED"
            stats.update(verified=p.returncode==0 and tag in p.stdout.splitlines(),checker=p.returncode)
        except subprocess.TimeoutExpired:
            stats["check_timeout"]=True
        stats["format"]="text LRAT" if used else "binary LRAT" if lrat else "binary DRAT"
    stats.update(check_s=clock()-start)
    if status=="UNSAT":
        stats["proof_sha256"]=sha(proof)
    return stats


def job(args):
    i,r,e,cpu=args
    cmd=["systemd-run","--user","--scope","-q","-p",f"MemoryMax={MEMORY}",
         "-p","MemorySwapMax=0","--","taskset","-c",str(cpu),"nice","-n","15",
         sys.executable,"-B","-m","np.benchmarks.atlas20.transfer","worker",str(i),r,e]
    result=json.loads(subprocess.check_output(cmd,timeout=CAP+CHECK+120))
    result.update(cpu=cpu,key=inputs[i]["gbd"][:8],release=r,backend=e)
    base.save(Path(f"trial-{i}-{r}-{e}.json"),result)
    print(i,r,e,result["status"],result["verified"],flush=True)
    return result


if __name__=="__main__":
    action=sys.argv[1]
    if action=="plan":
        base.save(PLAN,plan())
    elif action=="fetch":
        base.save(LOCK,lock())
    elif action in ("worker","run"):
        inputs=json.loads(LOCK.read_bytes())["instances"]
        if action=="worker":
            i,r,e=sys.argv[2:]
            with tempfile.TemporaryDirectory(dir=".") as name:
                print(json.dumps(solve(inputs[int(i)],r,e,Path(name))))
        else:
            if json.loads(LOCK.read_bytes())!=lock():
                raise RuntimeError("input drift")
            base.capacity()
            jobs=[(i,r,e) for i in range(len(inputs)) for e in ENGINES for r in FRONTS]
            total=int(Path("/proc/meminfo").read_text().split("MemTotal:")[1].split()[0])*1024
            if (len(jobs)*MEMORY+2_000_000_000)*2>total:
                raise RuntimeError("memory budget")
            with ThreadPoolExecutor(len(jobs)) as pool:
                results=list(pool.map(job,[(*item,92+j) for j,item in enumerate(jobs)]))
            base.save(Path("transfer.json"),dict(lock=sha(LOCK),trials=results))
    else:
        raise ValueError(action)
