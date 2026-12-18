"""Reproduce the three new structural results with original-input verification."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from np.benchmarks.atlas08.panel import get
from np.benchmarks.blind25.data import WORK, cnf
from np.native_sat.route import FRONT
from np.native_sat.bench import verify_lrat,verify_model
from np.native_sat.build import sha
from .inspect_cnf import PANEL

HERE=Path(__file__).resolve().parent
PATHS={"or_randxor":"or-parity","binary-tree-parity":"shortened","linear-equations":"field3"}


def replay(i,download):
    log=HERE/f"pilot{i}.json"
    scores=json.loads((log if log.exists() else WORK/log.name).read_bytes())["records"]
    for case in json.loads((PANEL/f"inputs{i}.json").read_bytes())["instances"]:
        name=case["family"]
        if name not in PATHS:
            continue
        if download and get({k:case[k] for k in ("family","filename","gbd","result","isohash")})!=case:
            raise ValueError("archive mismatch")
        src=cnf(case["gbd"])
        ref=next(r for r in scores if r["family"]==name)
        if sha(src)!=case["sha256"]:
            raise ValueError("input mismatch")
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            trace=Path(tmp)/"proof"
            p=subprocess.run([FRONT,"--lrat",src,trace],capture_output=True,timeout=10)
            fields=p.stdout.splitlines()[0].decode().split()[1:]
            stats=dict(zip(fields[::2],fields[1::2],strict=True))
            if stats["path"]!=PATHS[name] or ref["path"]!=stats["path"]:
                raise RuntimeError("unexpected path")
            if p.returncode==20 and ref["status"]=="UNSAT":
                if sha(trace)!=ref["sha256"]:
                    raise ValueError("proof mismatch")
                verify_lrat(src,trace)
                digest=sha(trace)
            elif p.returncode==10 and ref["status"]=="SAT":
                with src.open("rb") as f:
                    verify_model(f,p.stdout.decode().splitlines())
                # stdout comments include timings. Hash only replay model lines.
                digest=sha256(b"".join(l+b"\n" for l in p.stdout.splitlines() if l.startswith(b"v "))).hexdigest()
            else:
                raise RuntimeError("unexpected replay status")
            yield dict(family=name,sha256=digest,**{k:int(stats[k]) for k in (
                "projected","rank","partial","hypotheses","or_pairs","or_steps","core_rows",
                "copies","flips","proof_steps")})


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch",action="store_true")
    parser.add_argument("--shard",type=int,choices=(0,1))
    args=parser.parse_args()
    shards=(0,1) if args.shard is None else (args.shard,)
    print(json.dumps([r for i in shards for r in replay(i,args.fetch)],indent=2))
