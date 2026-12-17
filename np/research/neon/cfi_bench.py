"""Isolated Linux replay with a cgroup cap on every measured process tree."""
import argparse
import hashlib
from itertools import combinations
import json
from pathlib import Path
import platform
from random import Random
import resource
import subprocess
import sys
import tempfile
import time

CAP = 1_800_000_000
DIGEST = "7f0930ded4fc4d1e1d93825b075117ae09b81074baaa785f67640d0b4958840e"
PROOF = "46e7f7ea9b067bef03b15e8d30344495911de75856727f7b5dda10f64547a463"


def sha(path):
    with open(path,"rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def measure(command):
    cg = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    if not 0<=CAP-int((cg/"memory.max").read_text())<4096 or int((cg/"memory.swap.max").read_text()):
        raise RuntimeError("expected bounded scope")
    solve = Path(command[0]).name.startswith("cfi-rup")
    start = time.perf_counter()
    r = subprocess.run(command,capture_output=True,timeout=30 if solve else 300)
    dt = time.perf_counter()-start
    if solve:
        if r.returncode!=20 or dt>30 or b"s UNSATISFIABLE" not in r.stdout.splitlines():
            raise ValueError("solver failed")
    elif r.returncode or b"c VERIFIED" not in r.stdout.splitlines() or dt>300:
        raise ValueError("replay failed")
    return dict(seconds=round(dt,6),max_rss_bytes=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss*1024,
                group_peak=int((cg/"memory.peak").read_text()),exit=r.returncode,
                stdout=r.stdout.decode("ascii").splitlines())


def isolated(cmd):
    args = ["systemd-run","--user","--scope","-q","-p",f"MemoryMax={CAP}","-p","MemorySwapMax=0",
            "--","nice","-n","15",sys.executable,"-B",__file__,"--worker",*map(str,cmd)]
    return json.loads(subprocess.check_output(args,timeout=320))


def controls(solver,checker,tmp):
    # All optional cross exclusions on a signed, shuffled K2,2 with doubled edges.
    long = [(1,2,3,4),(5,6,7,8),(1,2,5,6),(3,4,7,8)]
    required = [(-a,-b) for row in long for a in row[:2] for b in row[2:]]
    optional = [(-a,-b) for a,b in combinations(range(1,9),2) if (a-1)//2+(b-1)//2==3]
    counts = dict(sat_unknown=0,unsat_verified=0)
    for mask in range(256):
        clauses = long+required+[c for i,c in enumerate(optional) if mask>>i & 1]
        rng = Random(6903+mask)
        signed = rng.sample(range(1,9),8)
        signed = [v if rng.randrange(2) else -v for v in signed]
        rng.shuffle(clauses)
        lines = [f"p cnf 8 {len(clauses)}"]
        for c in clauses:
            literals = [signed[abs(x)-1]*(1 if x>0 else -1) for x in c]
            rng.shuffle(literals)
            lines.append(" ".join(map(str,literals))+" 0")
        src,proof = tmp/"t.cnf",tmp/f"{mask}.lrat"
        src.write_text("\n".join(lines)+"\n")
        r = subprocess.run([solver,src,proof],timeout=5,capture_output=True)
        if mask<255:
            # At least one edge pair has an unexcluded representative choice.
            if r.returncode!=0 or proof.exists() or b"s UNKNOWN" not in r.stdout.splitlines():
                raise RuntimeError("failed SAT control")
            counts["sat_unknown"] += 1
        else:
            c = subprocess.run([checker,src,proof],timeout=5,capture_output=True)
            if r.returncode!=20 or c.returncode or b"c VERIFIED" not in c.stdout.splitlines():
                raise RuntimeError("failed UNSAT control")
            counts["unsat_verified"] += 1
    return counts


def run(solver,checker,src):
    if sha(src)!=DIGEST:
        raise ValueError("unexpected CNF")
    report = dict(input_sha256=DIGEST,proof_sha256=PROOF,
                  generator_sha256=sha(solver),checker_sha256=sha(checker),
                  driver_sha256=sha(__file__),cap=CAP,linux=platform.release(),
                  python=platform.python_version(),repeats=[])
    with tempfile.TemporaryDirectory(dir=".") as name:
        tmp = Path(name)
        report["controls"] = controls(solver,checker,tmp)
        for i in range(3):
            proof = tmp/f"full-{i}.lrat"
            trial = dict(generate=isolated([solver,src,proof]))
            if sha(proof)!=PROOF:
                raise ValueError("proof mismatch")
            trial["replay"] = isolated([checker,src,proof])
            report["repeats"].append(trial)
        # Negative control: remove all but a purported empty-clause step.
        damaged = tmp/"damaged.lrat"
        damaged.write_text("15027329 0 1 0\n")
        r = subprocess.run([checker,src,damaged],capture_output=True,timeout=300)
        if b"c VERIFIED" in r.stdout.splitlines() or b"c NOT VERIFIED" not in r.stdout.splitlines():
            raise ValueError("expected explicit rejection")
        report["bad_trace_rejected"] = True
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    if sys.argv[1:2]==["--worker"]:
        print(json.dumps(measure(sys.argv[2:])))
    else:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("solver",type=Path)
        parser.add_argument("checker",type=Path)
        parser.add_argument("cnf",type=Path)
        args = parser.parse_args()
        run(args.solver.resolve(),args.checker.resolve(),args.cnf)
