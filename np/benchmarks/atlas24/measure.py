"""Replay the five retired inputs with no CDCL backend, checking every exit."""
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import tempfile
from time import perf_counter

from .census import selected, source, read
from .rup import check_mutations

FRONT = Path("np/tmp/native-sat-v1/atlas-front")
OLD = Path("prior").resolve()
CHECK = Path("lrat-check").resolve()


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def trial(item, command):
    src = source(item)
    with tempfile.TemporaryDirectory() as work:
        proof = Path(work)/"answer.lrat"
        t = perf_counter()
        run = subprocess.run([*command,"--lrat",src,proof],timeout=30,capture_output=True)
        elapsed = perf_counter()-t
        lines = run.stdout.decode().splitlines()
        fields = next(line for line in lines if line.startswith("c path ")).split()[1:]
        data = dict(zip(fields[::2],fields[1::2],strict=True))
        path = data.pop("path")
        record = dict(path=path,seconds=elapsed,**{k:int(v) for k,v in data.items() if int(v)})
        if run.returncode==0 and path=="miss" and "s UNKNOWN" in lines and not proof.stat().st_size:
            return record
        if run.returncode==10 and "s SATISFIABLE" in lines and item["result"]=="sat":
            model = [int(x) for line in lines if line.startswith("v ") for x in line.split()[1:]]
            if model[-1:]!=[0] or sorted(map(abs,model[:-1]))!=list(range(1,item["n"]+1)):
                raise ValueError("partial model")
            values = set(model[:-1])
            rows = read(item)
            if proof.stat().st_size or not all(values.intersection(c) for c in rows):
                raise ValueError("bad assignment")
            record.update(checked="model",clauses=len(rows),model=sha256(run.stdout.split(b"\nv ",1)[1]).hexdigest())
        elif run.returncode==20 and "s UNSATISFIABLE" in lines and item["result"]=="unsat":
            t = perf_counter()
            check = subprocess.run([CHECK,src,proof],check=True,capture_output=True,timeout=60)
            if (b"c VERIFIED" not in check.stdout.splitlines() or b"WARNING" in check.stdout or
                    len(proof.read_bytes().splitlines())!=record["proof_steps"]):
                raise ValueError("bad proof")
            record.update(checked="LRAT",check_s=perf_counter()-t,proof=digest(proof),bytes=proof.stat().st_size)
        else:
            raise ValueError((src,run.returncode,run.stderr))
        return record


def fixtures():
    from ...tests.test_native_planning import shuffle, transport
    folder=Path("np/tmp/blind25/probe24/generated24")
    folder.mkdir(exist_ok=False,parents=True)
    for gates in (False,True):
        for t in (2,5,6):
            for bad in (False,True):
                n,rows=transport(t,gates=gates,bad=bad)
                name=f"{'gates' if gates else 'direct'}-{t}-{'unsat' if bad else 'sat'}"
                (folder/(name+".cnf")).write_bytes(shuffle(n,rows,seed=t))


def control(src):
    with tempfile.TemporaryDirectory() as work:
        proof=Path(work)/"control.lrat"
        run=subprocess.run([FRONT,"--lrat",src,proof],timeout=15,capture_output=True)
        fields=next(x for x in run.stdout.decode().splitlines() if x.startswith("c path ")).split()[1:]
        data=dict(zip(fields[::2],fields[1::2],strict=True))
        result=dict(input=digest(src),path=data["path"])
        if src.stem.endswith("-unsat") and run.returncode==20 and data["path"]=="separator":
            check=subprocess.run([CHECK,src,proof],capture_output=True,timeout=15,check=True)
            if b"c VERIFIED" not in check.stdout.splitlines():
                raise ValueError("unverified control")
            steps=proof.read_bytes().splitlines()
            if len(steps)!=int(data["proof_steps"]):
                raise ValueError("incorrect proof length")
            result.update(checked="LRAT",proof=digest(proof),steps=len(steps),cuts=int(data["separators"]))
            stripped,wrong=check_mutations(src,steps)
            result.update(strict=True,strict_rejections=2)
            for name,mutation in [("stripped",stripped),("wrong",wrong)]:
                steps[-1]=mutation
                proof.write_bytes(b"\n".join(steps)+b"\n")
                bad=subprocess.run([CHECK,src,proof],capture_output=True,timeout=15)
                if bad.returncode and b"c NOT VERIFIED" in bad.stdout.splitlines():
                    result[name]="rejected"
                elif not bad.returncode and b"c VERIFIED" in bad.stdout.splitlines():
                    result[name]="accepted"
                else:
                    raise ValueError("inconclusive control")
            if result["wrong"]!="rejected":
                raise ValueError("invalid nonunit hint accepted")
        elif src.stem.endswith("-sat") and run.returncode==10 and data["path"]=="planning":
            from ..atlas22.measure import check_model
            check_model(src,run.stdout.decode().splitlines())
            result.update(checked="model")
        else:
            raise ValueError((src,run.returncode,data))
        return result


def replay():
    arms = {"prior":[OLD], "disabled":[FRONT,"--no-planning"], "current":[FRONT]}
    cases = {}
    for item in selected():
        rows = {k:trial(item,cmd) for k,cmd in arms.items()}
        cases[item["gbd"]] = dict(input=item["sha256"],arms=rows)
        print(item["family"],[(x["path"],round(x["seconds"],4)) for x in rows.values()],flush=True)
    data = dict(prior=digest(OLD),current=digest(FRONT),checker=digest(CHECK),cases=cases)
    data["controls"]={src.stem:control(src) for src in sorted(Path("np/tmp/blind25/probe24/generated24").glob("*.cnf"))}
    if len(data["controls"])!=12:
        raise ValueError("missing controls")
    with Path("replay.json").open("x",encoding="ascii",newline="\n") as f:
        json.dump(data,f,indent=2)
        f.write("\n")


if __name__=="__main__":
    import sys
    if sys.argv[1:]==["--fixtures"]:
        fixtures()
    else:
        replay()
