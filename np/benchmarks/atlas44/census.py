"""Run the circuit census and certify sampled local miters. Linux only."""
import json
from pathlib import Path
import resource
import subprocess
import tempfile
import time

from np.benchmarks.atlas08.run import save
from np.benchmarks.blind25.data import cnf
from np.native_sat import route
from np.native_sat.bench import checker, verify_model, verify_lrat
from np.native_sat.build import sha
from .inputs import VERIFY, cases
from np.benchmarks.atlas43.report import read


def probe(directory, ident, a, b, balanced):
    src=directory/f"{ident}.cnf"
    proof=directory/f"{ident}.lrat"
    solver=route.BINARIES["cadical"]
    answer=subprocess.run([solver,"-q","--no-binary","--lrat","--modelalllits",
                           "-c","200",src,proof],capture_output=True,timeout=15)
    status={10:"difference",20:"identity",0:"limit"}[answer.returncode]
    record=dict(a=a,b=b,balanced=bool(balanced),result=status,cnf=sha(src))
    if answer.returncode==20:
        verify_lrat(src,proof,timeout=15)
        record["lrat"]=sha(proof)
    if answer.returncode==10:
        verify_model(src.read_bytes(),answer.stdout.decode("ascii").splitlines())
    return record


def main():
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    exe=Path("census").resolve()
    pins=read("freeze")["binaries"]
    if sha(route.BINARIES["cadical"])!=pins["solver"] or sha(checker(True))!=pins["lrat"]:
        raise ValueError("toolchain drift")
    records=[]
    for i in sorted(VERIFY,key=lambda j:cases[j]["m"]):
        c=cases[i]
        src=cnf(c["gbd"])
        if sha(src)!=c["sha256"]:
            raise ValueError("input drift")
        with tempfile.TemporaryDirectory(dir=".") as name:
            folder=Path(name)
            start=time.perf_counter()
            stats=json.loads(subprocess.check_output([exe,src,folder],timeout=300))
            elapsed=time.perf_counter()-start
            probes=[probe(folder,*map(int,line.split()))
                    for line in (folder/"pairs.txt").read_text().splitlines()]
        records.append(dict(index=i,gbd=c["gbd"],family=c["family"],solved=c["any"],
                            seconds=elapsed,**stats,probes=probes))
        print(i,flush=True)
    save(Path("study.json"),dict(source=sha(Path(__file__).with_name("census.cpp")),
         binary=sha(exe),peak_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
         records=records))


if __name__=="__main__":
    main()
