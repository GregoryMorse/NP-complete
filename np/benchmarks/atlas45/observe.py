"""Diagnostic only. Trace signed literal merges in a separate Kissat build."""
from pathlib import Path
import subprocess
import tempfile
import json
import os
import sys
from concurrent.futures import ThreadPoolExecutor
from np.benchmarks.blind25.build import WORK,binary
from .target import base, read, sha, cases
from .inputs import CIRCUITS, MULTIPLIERS


def build():
    if sha(binary("kissat")) != read("freeze")["binaries"]["kissat"]:
        raise ValueError("solver drift")
    root = WORK/"kissat-src"
    changed = {"sweep":("sweep_equivalences","lit","other"),
               "congruence":("congruent","larger","smaller")}
    objects = []
    for p in sorted(root.glob("*.c")):
        if p.stem not in changed:
            obj, = root.glob(p.stem+"-????????????????.o")
        else:
            marker,a,b = changed[p.stem]
            text = p.read_text()
            hook = f"INC ({marker});"
            if text.count(hook)!=1:
                raise ValueError("unexpected Kissat revision")
            event = ('fprintf(stderr,"'+p.stem+' %d %d\\n",'
                     f'kissat_export_literal(solver,{a}),kissat_export_literal(solver,{b}));')
            src = Path("obs-"+p.name)
            src.write_text(text.replace(hook,hook+" "+event))
            obj = src.with_suffix(".o")
            subprocess.run(["gcc","-O2","-DNDEBUG","-DQUIET","-std=gnu11","-I",root,
                            "-c",src,"-o",obj],check=True)
        objects.append(obj)
    subprocess.run(["gcc",*objects,"-lm","-o","observe"],check=True)


def one(item):
    j,i = item
    c = cases[i]
    path = base.cnf(c["gbd"])
    if sha(path)!=c["sha256"]:
        raise ValueError("input drift")
    with tempfile.TemporaryDirectory(dir=".") as name:
        log = Path(name)/"log"
        with log.open("wb") as stream:
            cmd = ["systemd-run","--user","--scope","-q","-p","MemoryMax=4000000000",
                   "-p","MemorySwapMax=0","--","nice","-n","15","taskset","-c",str(54+j),
                   "timeout","-s","KILL","60","./observe","--seed=0",path]
            code = subprocess.run(cmd,stdout=subprocess.DEVNULL,stderr=stream,timeout=85).returncode
        data = {"sweep":[],"congruence":[]}
        for line in log.read_text().splitlines():
            if line.split() and line.split()[0] in data:
                key,x,y = line.split()
                x,y = int(x),int(y)
                if not x or not y:
                    raise ValueError((i,x,y))
                data[key].append((x,y))  # Keep extension variables in transitive closure.
        path = Path(f"events-{i}.json")
        base.base.save(path,data)
        return dict(index=i,gbd=c["gbd"],code=code,sha=sha(path),**{k:len(v) for k,v in data.items()})


if __name__=="__main__":
    if sys.argv[1]=="build":
        build()
    else:
        if os.getloadavg()[0]>24:
            raise RuntimeError("defer")
        with ThreadPoolExecutor(7) as pool:
            rs = list(pool.map(one,enumerate(CIRCUITS+MULTIPLIERS)))
        base.base.save(Path("observed.json"),dict(source=sha(Path(__file__)),
                       binary=sha(Path("observe")),records=rs))
        print(rs)
