"""Retired inputs only. Capture route, complete replayable models and independent bounds."""
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

from np.native_sat.bench import verify_model
from np.native_sat.build import sha
from np.native_sat.route import FRONT
from .bound import study
from .inputs import HERE, GATES, CHOICES, CONTROL, cases


def run(exe, path, item, flags=()):
    with TemporaryDirectory(dir=".") as scratch:
        proof = Path(scratch)/"proof"
        start = perf_counter()
        p = subprocess.run([exe, "--lrat", "--seed=0", *flags, path, proof],
                           capture_output=True, timeout=15)
        wall = perf_counter()-start
        lines = p.stdout.decode("ascii").splitlines()
        fields = next(line for line in lines if line.startswith("c path ")).split()[1:]
        data = dict(zip(fields[::2], fields[1::2], strict=True))
        result = dict(path=data.pop("path"), seconds=wall,
                      **{k:int(v) for k,v in data.items() if int(v)})
        if proof.stat().st_size:
            raise ValueError("unexpected proof")
        if p.returncode==10 and "s SATISFIABLE" in lines and item["result"]=="sat":
            start = perf_counter()
            with path.open("rb") as f:
                verify_model(f,lines)
            result["check_seconds"] = perf_counter()-start
            model = sum(1 << (int(x)-1) for line in lines if line.startswith("v ")
                        for x in line.split()[1:] if int(x)>0)
            result["model"] = hex(model)
        elif p.returncode!=0 or "s UNKNOWN" not in lines or result["path"]!="miss":
            raise ValueError((p.returncode, result))
        return result


def density(rows, n):
    # Direct mutexes only, no assumption that overlapping demands are domains.
    edges = {tuple(sorted(c)) for c in rows if len(c)==2}
    positive = [c for c in rows if 3<=len(c)<=64 and min(c)>0]
    exact = [c for c in positive if all(tuple(sorted((-x,-y))) in edges
             for i,x in enumerate(c) for y in c[:i])]
    degree = Counter(x for c in exact for x in c)
    return dict(positive=len(positive), explicit=len(exact), covered=len(degree),
                overlapping=sum(v>1 for v in degree.values()), variables=n)


def verify_witness(item, path, model):
    if sha(path)!=item["sha256"] or model<0 or model.bit_length()>item["n"]:
        raise ValueError("incorrect input or model")
    values = (x if model>>(x-1)&1 else -x for x in range(1,item["n"]+1))
    with path.open("rb") as f:
        verify_model(f,["v "+" ".join(map(str,values))+" 0"])


def measure():
    old = Path("old-front").resolve()
    if sha(old)!=json.loads((HERE.parent/"atlas25/results.json").read_bytes())["front"]:
        raise ValueError("wrong 2.5 control")
    results = {}
    for key,item in cases().items():
        src = Path("cases")/(key+".cnf")
        if sha(src)!=item["sha256"]:
            raise ValueError("wrong input")
        record = dict(sha256=item["sha256"], n=item["n"], m=item["m"])
        results[key] = record
        if key in GATES:
            record["gates"] = json.loads(subprocess.check_output(["./gates",src], timeout=120))
        if key in CHOICES or key==CONTROL:
            with src.open("rb") as f:
                rows = [tuple(map(int,l.split()[:-1])) for l in f
                        if l.strip() and l[:1] not in (b"p",b"c")]
            if len(rows)!=item["m"]:
                raise ValueError("unexpected layout")
            record["widths"] = dict(sorted(Counter(map(len,rows)).items()))
            record["density"] = density(rows,item["n"])
            if item["family"]=="sliding-puzzle":
                record["projection"] = study(rows)
            del rows
        record["prior"] = run(old,src,item)
        repeat = 3 if item["family"] in ("sliding-puzzle","minimal-superpermutation") else 1
        trials = [run(FRONT,src,item) for _ in range(repeat)]
        record["trials"] = trials
        if any(t.get("model")!=trials[0].get("model") for t in trials):
            raise ValueError("model instability")
        if "model" in trials[0]:
            record["bits"] = trials[0]["model"]
            for t in trials:
                del t["model"]
            verify_witness(item,src,int(record["bits"],16))
            if key!=CONTROL:
                opt = "--no-packing" if key=="97f2d368" else "--no-planning"
                record["disabled"] = run(FRONT,src,item,[opt])
        if "model" in record["prior"]:
            record["prior"]["same_model"] = record["prior"].pop("model")==record.get("bits")
    return dict(prior=sha(old), front=sha(FRONT), census=sha(Path("gates")), results=results)


if __name__=="__main__":
    print(json.dumps(measure(), indent=2))
