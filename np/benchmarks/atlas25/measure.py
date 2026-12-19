"""Matched frontend runs on the two locked inputs. Use a private working copy."""
from collections import Counter
import json
from hashlib import sha256
from pathlib import Path
from random import Random
import subprocess
import tempfile
from time import perf_counter

from np.native_sat import route
from np.native_sat.bench import verify_model
from ..atlas24.census import selected,source,read
from .strict import check
from .study import study
from .controls import instance,possible


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def encode(n,rows):
    return (f"p cnf {n} {len(rows)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in rows)).encode()


def trial(src,rows,expected,cmd=None):
    if cmd is None:
        cmd=[route.FRONT]
    with tempfile.TemporaryDirectory() as work:
        proof=Path(work)/"proof"
        start=perf_counter()
        run=subprocess.run([*cmd,"--lrat",src,proof],timeout=30,capture_output=True)
        elapsed=perf_counter()-start
        lines=run.stdout.decode().splitlines()
        fields=next(x for x in lines if x.startswith("c path ")).split()[1:]
        data=dict(zip(fields[::2],fields[1::2],strict=True))
        path=data.pop("path")
        record=dict(path=path,seconds=elapsed,**{k:int(v) for k,v in data.items() if int(v)})
        record["input"]=digest(src)
        if run.returncode!=expected:
            raise ValueError((run.returncode,expected,record,run.stderr[:200]))
        if expected==0:
            if "s UNKNOWN" not in lines or proof.stat().st_size:
                raise ValueError("invalid fallback")
        elif expected==10:
            if "s SATISFIABLE" not in lines or proof.stat().st_size:
                raise ValueError("missing model")
            verify_model(src.read_bytes(),lines)
            values={int(x) for l in lines if l.startswith("v ") for x in l.split()[1:]}
            if not all(values.intersection(c) for c in rows):
                raise ValueError("failed clause")
            record["model"]=sha256(run.stdout.split(b"\nv ",1)[1]).hexdigest()
            if len(rows)>3000:
                record["word"]="".join(str(1+(v-1)%4) for v in range(1,133) if v in values)
        else:
            if "s UNSATISFIABLE" not in lines:
                raise ValueError("unexpected status")
            start=perf_counter()
            verify=subprocess.run(["./lrat-check",src,proof],check=True,capture_output=True,timeout=60)
            if b"c VERIFIED" not in verify.stdout.splitlines() or b"WARNING" in verify.stdout:
                raise ValueError("unverified")
            record.update(check_s=perf_counter()-start,bytes=proof.stat().st_size,proof=digest(proof))
            start=perf_counter()
            with proof.open("rb") as f:
                record["strict"]=check(rows,f)
            record["strict_s"]=perf_counter()-start
            if sum(record["strict"].values())!=record["proof_steps"]:
                raise ValueError("wrong proof length")
        return record


def controller(src):
    results={}
    for label,ms in [("fixed",0),("adaptive",3000)]:
        with tempfile.TemporaryDirectory() as temp:
            report=route.solve(src,Path(temp)/"result",backend="none",
                               seconds=5,front_ms=1000,planning_ms=ms)
            results[label]=report
    return results


def experiments():
    items={r["family"]:r for r in selected()}
    item=items["minimal-superpermutation"]
    src,rows=source(item),read(item)
    prior=Path("prior").resolve()
    data=dict(prior=digest(prior),front=digest(route.FRONT),checker=digest(Path("lrat-check")),
              audit=study(rows),runs={})
    runs=data["runs"]
    for k,cmd,expected in [("prior",[prior],0),("disabled",[route.FRONT,"--no-packing"],0),
                           ("current",[route.FRONT],20)]:
        runs[k]=trial(src,rows,expected,cmd)
        print(k,runs[k],flush=True)

    def test(name,n,cs,expected):
        with tempfile.TemporaryDirectory() as temp:
            file=Path(temp)/"input.cnf"
            file.write_bytes(encode(n,cs))
            row=trial(file,cs,expected)
            if row["path"]!="packing":
                raise ValueError("unexpected path")
            if name:
                runs[name]=row
                print(name,row,flush=True)
            return row

    n=item["n"]
    opened=[c for c in rows if len(c)!=132]
    result=test("no_blocker",n,opened,10)
    if result["word"]!=data["audit"]["word"]:
        raise ValueError("different projection")
    test("no_pins",n,[c for c in rows if len(c)>1],10)
    test("short",n,[c[:-1] if len(c)==30 else c for c in opened],20)
    rng=Random(25)
    ids=[rng.choice([-1,1])*v for v in range(1,n+1)]
    rng.shuffle(ids)
    renamed=[[ids[abs(x)-1]*(1 if x>0 else -1) for x in c] for c in rows]
    rng.shuffle(renamed)
    test("renamed",n,renamed,20)
    test("reversed",n,[c[::-1] if len(c)==30 else c for c in rows],20)
    data["controls"]={}
    for m in (5,6):
        outcomes=Counter()
        for mask in range(1<<m):
            feasible=possible(m,mask)
            test(None,4*m,instance(m,mask,mask+1),10 if feasible else 20)
            outcomes["sat" if feasible else "unsat"]+=1
        data["controls"][m]=outcomes
    puzzle=source(items["sliding-puzzle"])
    data["puzzle"]=dict(input=digest(puzzle),**controller(puzzle))
    data["controller"]=controller(src)
    return data


if __name__=="__main__":
    result=experiments()
    with Path("results25.json").open("x",encoding="ascii",newline="\n") as f:
        json.dump(result,f,indent=2)
        f.write("\n")
