"""Paired frontend regression on retired targets, with optional strict replay."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from time import perf_counter

from np.native_sat import route
from np.native_sat.build import sha
from np.benchmarks.atlas33.strict import check, clauses

HERE = Path(__file__).parent
VERSIONS = ("old", "new")
GI = {"0a11a3dc", "6ff70a3a", "0ed8c064", "4dfe7816", "519ec7e2", "161a7382", "2748e075"}
MISSES = {"4dfe7816", "519ec7e2", "161a7382", "2748e075"}
NEW = {"87ec32f7", "0fa86232", "0041051c", "2dd4b14a", "54ab5a53", "faea4b57", "11564298"}


def validate(src, proof):
    t = perf_counter()
    r = subprocess.run(["./checker", src, proof], capture_output=True, timeout=90)
    if r.returncode or b"c VERIFIED" not in r.stdout.splitlines():
        raise ValueError((src, r.returncode, r.stdout[-256:], r.stderr[-256:]))
    return dict(check=perf_counter()-t, digest=sha(proof), size=proof.stat().st_size)


def measure(src, version, direct):
    route.BINARIES["front"] = Path(version+"-front").resolve()
    with tempfile.TemporaryDirectory(dir=".") as name:
        d = Path(name)
        t = perf_counter()
        status, end, stats = route.attempt("front", src, d, t+(15 if direct else .1), 0,
            support_deadline=t+6, completion_deadline=t+3, binary_deadline=t+.6)
        row = dict(version=version, status=status, seconds=end-t, stats={k:v for k,v in stats.items() if v})
        if status == "UNSAT":
            row.update(validate(src,d/"proof"))
        elif status not in ("UNKNOWN", "TIMEOUT"):
            raise ValueError((src,status))
        return row


def probe(src, version):
    lines = subprocess.check_output(["./"+version+"-probe",src,"gi"], timeout=45).splitlines()
    result = json.loads(lines[-1])
    result["ready"] = lines[0] == b"c support-ready"
    if result["residual"]:
        result["residual"].pop("projection",None)
    return result


def repeat(case, src, digest):
    with tempfile.TemporaryDirectory(dir=".") as name:
        proof = Path(name)/"proof"
        r = subprocess.run(["./new-front", "--lrat", src, proof], capture_output=True, timeout=25)
        if r.returncode != 20 or sha(proof) != digest:
            raise ValueError("unreproduced refutation")
        with proof.open("rb") as f:
            return check(clauses(src,case),case["m"],f)


def main():
    cases = json.loads((HERE/"targets.json").read_bytes())
    executables = {name:sha(Path(name)) for name in
                   ("checker","new-front","old-front","new-probe","old-probe")}
    pins = json.loads((HERE.parent/"atlas33/freeze.json").read_bytes())["binaries"]
    if executables["checker"]!=pins["lrat"] or executables["old-front"]!=pins["30"]:
        raise ValueError("control binary drift")
    output = dict(binaries=executables,targets=sha(HERE/"targets.json"),cases={})
    for case in cases:
        key = case["gbd"][:8]
        src = Path(key+".cnf")
        if sha(src)!=case["sha256"] or key in output["cases"]:
            raise ValueError(key)
        rows = output["cases"][key] = dict(timed=[])
        for rep in range(3):
            for v in VERSIONS[::(-1 if rep%2 else 1)]:
                rows["timed"].append(measure(src,v,False))
        if key in GI:
            rows["probe"] = {v:probe(src,v) for v in VERSIONS}
        if key not in MISSES:
            rows["direct"] = direct = measure(src,"new",True)
            if direct["status"]!="UNSAT":
                raise ValueError((key,direct))
            if key in NEW:
                rows["strict"] = repeat(case,src,direct["digest"])
        print(key,[(t["status"],round(t["seconds"]*1000)) for t in rows["timed"]],file=sys.stderr,flush=True)
    print(json.dumps(output,indent=2))


if __name__=="__main__":
    main()
