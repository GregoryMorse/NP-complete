"""Paired frontend-only replay. No CDCL arm or unverified solve credit."""
import json
from pathlib import Path
import subprocess
import tempfile
from time import perf_counter
from .inspect_panel import BINS, PANEL, inputs, sha

OLD=Path("old/bin/atlas-front")
FRONT=BINS/"atlas-front"
CHECK=BINS/"lrat-check"
ARMS={"20":[OLD],"off":[FRONT,"--no-discovery"],"21":[FRONT]}


def trial(src,arm):
    with tempfile.TemporaryDirectory(dir=".") as name:
        proof=Path(name)/"trace"
        start=perf_counter()
        run=subprocess.run([*ARMS[arm],"--lrat",src,proof],timeout=10,capture_output=True)
        end=perf_counter()
        fields=next(x for x in run.stdout.decode().splitlines() if x.startswith("c path ")).split()[1:]
        values=dict(zip(fields[::2],fields[1::2],strict=True))
        route=values.pop("path")
        stats={k:int(v) for k,v in values.items() if int(v)}
        record=dict(arm=arm,path=route,seconds=end-start,stats=stats,bytes=proof.stat().st_size)
        if run.returncode==0 and route=="miss" and not record["bytes"]:
            return record
        if run.returncode!=20 or b"s UNSATISFIABLE" not in run.stdout.splitlines():
            raise ValueError((src,run.returncode,run.stderr))
        start=perf_counter()
        replay=subprocess.run([CHECK,src,proof],timeout=30,capture_output=True)
        record["check_s"]=perf_counter()-start
        if replay.returncode or b"c VERIFIED" not in replay.stdout.splitlines():
            raise ValueError(replay.stdout[-500:])
        record["digest"]=sha(proof)
        with proof.open("rb") as f:
            if sum(1 for _ in f)!=stats["proof_steps"]:
                raise ValueError("step count")
        if route=="implied-hall" and arm=="21":
            dst=Path("matching.lrat")
            if dst.exists():
                if sha(dst)!=record["digest"]:
                    raise ValueError("trace changed")
            else:
                dst.write_bytes(proof.read_bytes())
        return record


def run():
    pins=json.loads((PANEL/"freeze.json").read_bytes())["binaries"]
    if pins["20"]!=sha(OLD) or pins["lrat"]!=sha(CHECK):
        raise ValueError("unexpected baseline or checker")
    cases=[]
    for i,(item,path) in enumerate(inputs()):
        target=item["gbd"].startswith("912b89dd")
        records=[]
        for r in range(5 if target else 1):
            order=list(ARMS)
            j=(r+i)%len(order)
            for arm in order[j:]+order[:j]:
                data=trial(path,arm)
                if data["bytes"] and item["result"]!="unsat":
                    raise ValueError(item["gbd"])
                records.append(data)
        print(item["gbd"][:8],[(x["arm"],x["path"],round(x["seconds"]*1000,3)) for x in records[:3]],flush=True)
        cases.append(dict(gbd=item["gbd"],runs=records))
    checks=subprocess.check_output(["./check-barrier"],text=True,timeout=60).splitlines()
    return dict(lock=sha(PANEL/"inputs.json"),current=sha(FRONT),previous=sha(OLD),
                checker=sha(CHECK),barrier_check=sha(Path("check-barrier")),
                graphs=[list(map(int,line.split())) for line in checks],cases=cases)


if __name__=="__main__":
    Path("replay.json").write_text(json.dumps(run(),indent=2)+"\n")
