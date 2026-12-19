"""Generate test inputs locally, then replay on Linux under a separate checkout."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from ..atlas21.inspect_panel import BINS, PANEL, sha

PREVIOUS = Path("old/bin/atlas-front")
FRONT = BINS/"atlas-front"
CHECK = BINS/"lrat-check"
FIXTURES = Path("np/tmp/blind25/probe22/generated")


def fixtures():
    from ...tests.test_native_projection import assignment, planes, base
    for i, mode in enumerate(("sequential","mixed","path")):
        cases = {"component": assignment([[0],*[range(4)]*4],mode)}
        n, rows = assignment([range(3)]*4+[range(3,6)], mode)
        cases["clique"] = n, rows+[[1,4,7,10]]
        for p in (2,3,5,7,11):
            for bad in (False,True):
                label = "unsat" if bad else "sat"
                cases[f"field-{p}-{label}"] = planes(p,bad,mode)
        for tag,(n,rows) in cases.items():
            yield f"{tag}-{mode}", base.encode(n,rows,seed=12+i)


def check_model(src, lines):
    # The generated fixtures use a single clause per line.
    raw = src.read_text().splitlines()
    n = int(raw[0].split()[2])
    model = [int(x) for line in lines if line.startswith("v ") for x in line.split()[1:]]
    if model[-1:] != [0] or sorted(map(abs,model[:-1])) != list(range(1,n+1)):
        raise ValueError("partial model")
    values = set(model[:-1])
    if not all(any(int(x) in values for x in row.split()[:-1]) for row in raw[1:]):
        raise ValueError("invalid model")


def trial(src, args, proof):
    run = subprocess.run([*args,"--lrat",src,proof],timeout=15,capture_output=True)
    lines = run.stdout.decode().splitlines()
    fields = next(line for line in lines if line.startswith("c path ")).split()[1:]
    st = dict(zip(fields[::2],fields[1::2],strict=True))
    path = st.pop("path")
    if run.returncode == 0:
        if path!="miss" or proof.read_bytes() or "s UNKNOWN" not in lines:
            raise ValueError("invalid miss")
        return {"path":path}
    record = dict(path=path, **{k:int(v) for k,v in st.items() if int(v) and not k.endswith("_us")})
    if run.returncode == 10 and "s SATISFIABLE" in lines:
        check_model(src,lines)
        record["checked"] = "model"
    elif run.returncode == 20 and "s UNSATISFIABLE" in lines:
        check = subprocess.run([CHECK,src,proof],capture_output=True,timeout=30,check=True)
        if b"c VERIFIED" not in check.stdout.splitlines():
            raise ValueError("checker rejected proof")
        if len(proof.read_bytes().splitlines())!=record["proof_steps"]:
            raise ValueError("trace length")
        record.update(checked="LRAT", proof=sha(proof))
    else:
        raise ValueError((src,run.returncode,run.stderr))
    return record


def replay():
    sources = sorted(FIXTURES.glob("*.cnf"))
    if len(sources) != 36:
        raise ValueError("incomplete fixtures")
    for item in json.loads((PANEL/"inputs.json").read_bytes())["instances"]:
        if item["family"] in ("perfect-matching","rubikcube"):
            src = Path("cases")/(item["gbd"]+".cnf")
            if sha(src)!=item["sha256"]:
                raise ValueError(src)
            sources.append(src)
    arms = {"21":[PREVIOUS],"off":[FRONT,"--no-discovery"],"22":[FRONT]}
    out = dict(previous=sha(PREVIOUS),current=sha(FRONT),checker=sha(CHECK),cases=[])
    with tempfile.TemporaryDirectory(dir=".") as scratch:
        for i,src in enumerate(sources):
            runs = {k:trial(src,v,Path(scratch)/f"{i}-{k}.lrat") for k,v in arms.items()}
            out["cases"].append(dict(name=src.stem,sha256=sha(src),runs=runs))
    return out


if __name__=="__main__":
    if sys.argv[1:]==["--generate"]:
        FIXTURES.mkdir(parents=True, exist_ok=False)
        for tag,data in fixtures():
            (FIXTURES/(tag+".cnf")).write_bytes(data)
    else:
        out = replay()
        Path("projection.json").write_text(json.dumps(out,indent=2)+"\n")
        from collections import Counter
        for arm in ("21","off","22"):
            print(arm, Counter(r["runs"][arm]["path"] for r in out["cases"]))
