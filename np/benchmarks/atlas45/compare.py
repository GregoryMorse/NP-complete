"""Paired backend-only and projection trials. Only a joined proof earns credit."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
from time import perf_counter as now

from .target import trial,base,read,sha,cases,route,capacity
from .inputs import CIRCUITS,MULTIPLIERS
from np.native_sat.bench import verify_lrat

EXE = Path("sweep").absolute()
JOIN = EXE.parent/"np/tmp/native-sat-v1/atlas-rewrite"
ARMS = ("cadical","kissat","rup","full")


def projection(src,folder,mode):
    begin=now()
    stats=json.loads(subprocess.check_output([EXE,src,folder,mode],timeout=45))
    return dict(stats,seconds=now()-begin)


def timed(i,arm,folder,start):
    stop=start+base.SOLVE
    src=base.cnf(cases[i]["gbd"])
    result={}
    if arm in ("cadical","kissat"):
        return route.solve(src,folder/"raw",backend=arm,seed=0,front_ms=0,
                           proof_mode="text" if arm=="cadical" else "binary-drop",
                           seconds=base.SOLVE,check_seconds=base.CHECK)
    stats=projection(src,folder,arm)
    result["projection"]=stats
    changed=bool(stats.get("merged",0))
    job=folder/"backend"
    job.mkdir()
    status,_,_=route.attempt("cadical",folder/"rewrite.cnf" if changed else src,
                             job,stop,0,proof_mode="text")
    if status=="SAT":
        raise RuntimeError("unexpected SAT on locked UNSAT input")
    if status=="UNSAT":
        proof=job/"proof"
        if changed:
            try:
                subprocess.run([JOIN,"join",folder],timeout=max(0,stop-now()),check=True)
            except subprocess.TimeoutExpired:
                return dict(result,status="TIMEOUT",seconds=now()-start)
            proof=folder/"prefix"
        solve=now()-start
        if solve>base.SOLVE:
            return dict(result,status="TIMEOUT",seconds=solve)
        before=now()
        verify_lrat(src,proof,timeout=base.CHECK)
        result.update(status="UNSAT",seconds=solve,certificate="LRAT",check_seconds=now()-before,
                      proof_sha256=sha(proof),trace_bytes=proof.stat().st_size)
    else:
        result.update(status=status,seconds=now()-start)
    return result


def worker(i,s,a,cpu):
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    os.sched_setaffinity(0,{cpu})
    group=Path("/sys/fs/cgroup")/Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    def stat(k):
        return int((group/("memory."+k)).read_text())
    if not 0<=base.MEMORY-stat("max")<os.sysconf("SC_PAGE_SIZE") or stat("swap.max"):
        raise RuntimeError("invalid scope")
    with tempfile.TemporaryDirectory(dir=".") as name:
        start=now()
        try:
            r=timed(i,a,Path(name),start)
        except subprocess.TimeoutExpired as e:
            if e.timeout!=base.CHECK:
                raise
            r=dict(status="CHECK_TIMEOUT")
        except Exception:
            if not int(dict(x.split() for x in (group/"memory.events").read_text().splitlines())["oom_kill"]):
                raise
            r=dict(status="OOM")
    return dict(r,index=i,seed=s,gbd=cases[i]["gbd"],arm=a,cpu=cpu,peak=stat("peak"))


def block(item):
    j,i=item
    c=cases[i]
    if sha(base.cnf(c["gbd"]))!=c["sha256"]:
        raise ValueError("input drift")
    order=sorted(ARMS,key=lambda a:sha256((c["gbd"]+"/45/"+a).encode()).digest())
    return [trial("np.benchmarks.atlas45.compare",i,0,a,54+j) for a in order]


if __name__=="__main__":
    if sys.argv[1]=="worker":
        _,_,i,s,a,cpu=sys.argv
        print(json.dumps(worker(int(i),int(s),a,int(cpu))))
    else:
        capacity(7)
        tools=dict(solver=route.BINARIES["cadical"],kissat=route.BINARIES["kissat"],
                   lrat=base.checker(True),drat=base.checker(False))
        pins={k:sha(f) for k,f in tools.items()}
        if not pins.items()<=read("freeze")["binaries"].items():
            raise ValueError("tool drift")
        with ThreadPoolExecutor(7) as pool:
            rs=[r for group in pool.map(block,enumerate(CIRCUITS+MULTIPLIERS)) for r in group]
        base.base.save(Path("compare.json"),dict(binaries=pins,sweep=sha(EXE),join=sha(JOIN),
                       source=sha(Path(__file__).with_name("sweep.cpp")),runner=sha(Path(__file__)),trials=rs))
