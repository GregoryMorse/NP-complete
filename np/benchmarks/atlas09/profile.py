"""Instrument the retired 0.8 C++ sources in a temporary directory, never in place."""
from pathlib import Path
import json
import shutil
import subprocess
import sys
import tempfile

from np.benchmarks.blind25.data import WORK, cnf
from np.native_sat.build import sha
from .inspect_cnf import PANEL

CLOCK = """
#include <chrono>
static auto since = std::chrono::steady_clock::now();
static void mark(const char *phase) {
    auto now=std::chrono::steady_clock::now();
    auto us=std::chrono::duration_cast<std::chrono::microseconds>(now-since).count();
    std::printf("%s %lld\\n",phase,(long long)us);
    since=now;
}
"""


def instrument(parent):
    native = PANEL.parents[1]/"native_sat"
    dst = parent/"source"
    shutil.copytree(native,dst)
    timings = {
        "rewrite.cpp":[("Trace t(src,lr);","trace"),('t.proof=output(dir/"prefix");',"index")],
        "lex.hpp":[("return h;","refine",True),
                   ("incident[std::abs(l)].push_back(i);","incident"),
                   ("Rows group=search.discover(adaptive ? 256 : 64);","initial"),
                   ("auto alt=Slice(search).discover();","slices")]}
    freeze=json.loads((PANEL/"freeze.json").read_bytes())["sources"]
    for file,checks in timings.items():
        p=dst/"rewrite"/file
        if sha(p)!=freeze["np/native_sat/rewrite/"+file]:
            raise RuntimeError("run against frozen 0.8 sources")
        src=p.read_text()
        if file=="rewrite.cpp":
            src="#include <cstdio>\n"+CLOCK+src
        for needle,label,*before in checks:
            if src.count(needle)!=1:
                raise ValueError(needle)
            mark=f'mark("{label}");'
            src=src.replace(needle,mark+needle if before else needle+mark)
        p.write_text(src)
    tool=parent/"instrumented"
    subprocess.run(["g++","-std=c++17","-O3",dst/"rewrite/rewrite.cpp","-o",tool],check=True)
    return tool


def measure(i):
    configs = {r["gbd"]:r for r in json.loads((PANEL/f"results{i}.json").read_bytes())["records"]
               if r["engine"]=="atlas" and (r["stage"]=="cap" or r["family"]=="graph-coloring")}
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        root=Path(tmp)
        tool=instrument(root)
        for gbd,item in configs.items():
            runs=[]
            for _ in range(3):
                with tempfile.TemporaryDirectory(dir=root) as work:
                    target=Path(work)/"data"
                    p=subprocess.run([tool,"adaptive","lrat",cnf(gbd),target],check=True,
                                     timeout=15,capture_output=True,text=True)
                    runs.append({key:int(value) for key,value in
                                 (l.split() for l in p.stdout.splitlines())})
            yield dict(gbd=gbd,family=item["family"],us=runs)


if __name__=="__main__":
    print(json.dumps(list(measure(int(sys.argv[1]))),indent=2))
