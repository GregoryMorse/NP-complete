"""Audit archived evidence offline or verify all certificates against locked DIMACS."""
from collections import Counter
import hashlib
import json
import lzma
from pathlib import Path
import sys
import tempfile

from np.benchmarks.blind25.data import WORK, cnf, sha
from np.native_sat.bench import verify_lrat, verify_model
from .count import count
from .diagnostic import CONFIGS, STRUCTURE, SWINGS, inputs

HERE = Path(__file__).parent
FILES = {
    "diagnostic.json": "a5f4f82bf20359be6f25bcce97ff188c1a2271970939b3517c74951bfe6f565f",
    "initial.json": "ebf481d28effc093991747362c4a28ee48f9890acb91fd291412fd7bbacd6a0b",
    "certificates/targeted.json": "e6f5e283cedada7ed68e70ef7a4624bbc182027f607f24b26c06a53ffd867007",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def validate(replay=False):
    for name,digest in FILES.items():
        require(sha(HERE/name)==digest, name)
    control, initial, final = [json.loads((HERE/f).read_bytes()) for f in FILES]
    cases=inputs()
    require(sha(HERE/"integrated.json")=="2241305f44a61bdb77b09e775d48e34a686181f0ae6a80169477555094d2ca64",
            "changed integrated run")
    integrated=json.loads((HERE/"integrated.json").read_bytes())
    require(sha(HERE/"count.json")=="f18803fcd1af355332cb325d12ce75060e80dfc02c3d0f82957a7a2adf8c16be",
            "changed count")
    for key in ("tools","sources","script","lock","cap","seed"):
        require(integrated["environment"][key]==final["environment"][key], "environment mismatch")
    for data in (control,initial,final,integrated):
        require(data["environment"]["lock"]==sha(HERE.parent/"atlas04/inputs.json"), "input lock")
        for r in data["records"]:
            case=cases[r["family"]]
            require(case["gbd"]==r["gbd"], "case mismatch")
            if r["status"]!="TIMEOUT":
                require(r["status"].lower()==case["result"] and r["check_seconds"]>=0,
                        "unverified verdict")
    require(len(control["records"])==20, "control size")
    for name in SWINGS:
        records={r["mode"]:r for r in control["records"] if r["family"]==name}
        require(records.keys()==CONFIGS.keys(), "control modes")
        for a,b in (("plain","eager"),("pause","default")):
            left,right=records[a],records[b]
            require(left["resume"]["scans"]==0 and right["resume"]["scans"]==1, "wrong ablation")
            for key in ("decisions","conflicts","phases","guided","warmup","path"):
                require(left["stats"][key]==right["stats"][key], f"control divergence {name} {key}")
    schedule=Counter((f,b,t) for f in STRUCTURE for b in ("none","cadical","kissat")
                     for t in range(3 if b=="none" else 1))
    for data in (initial,final):
        require(Counter((r["family"],r["backend"],r["trial"]) for r in data["records"])==schedule,
                "targeted schedule")
    report={}
    for name in STRUCTURE:
        records=[r for r in final["records"] if r["family"]==name]
        for r in records:
            require(r["engine"]=="front" and len(r["stages"])==1 and
                    r["seconds"]<=r["front_ms"]/1000, "frontend did not finish in time")
        saved,=[r for r in records if "archive" in r]
        other,=[r for r in integrated["records"] if r["family"]==name]
        require(other["status"]==saved["status"] and
                other["stats"]["path"]==saved["stages"][0]["stats"]["path"], "integrated path")
        archive=HERE/"certificates"/saved["archive"]
        require(sha(archive)==saved["digest"], "changed certificate")
        content=lzma.decompress(archive.read_bytes())
        if saved["status"]=="UNSAT":
            digest=hashlib.sha256(content).hexdigest()
            require(all(r["proof_sha256"]==digest for r in records+[other]), "different replay trace")
            require(len(content.splitlines())==saved["stages"][0]["stats"]["proof_steps"],
                    "addition count")
        if not replay:
            continue
        src=cnf(saved["gbd"])
        require(sha(src)==cases[name]["sha256"], "DIMACS changed")
        if saved["status"]=="UNSAT":
            with tempfile.TemporaryDirectory(dir=WORK) as tmp:
                proof=Path(tmp)/"archived.lrat"
                proof.write_bytes(content)
                verify_lrat(src,proof)
        else:
            verify_model(src.read_bytes(),content.decode("ascii").splitlines())
            if name=="random-graph-xorsat":
                report=graph_count(src,content,cases[name]["n"])
    if replay:
        require(json.loads(json.dumps(report))==json.loads((HERE/"count.json").read_bytes()),
                "model count mismatch")
    return report


def graph_count(src, model, n):
    # This locked instance has one clause per line. Check that convention.
    clauses=[]
    for line in src.read_text(encoding="ascii").splitlines():
        if line.startswith(("p","c")) or not line.strip():
            continue
        vals=list(map(int,line.split()))
        require(vals[-1]==0 and 0 not in vals[:-1], "expected one clause per line")
        clauses.append(vals[:-1])
    bits=[False]*n
    for line in model.splitlines():
        if line.startswith(b"v "):
            for x in map(int,line.split()[1:]):
                if x:
                    bits[abs(x)-1]=x>0
    return count(n,clauses,bits)


if __name__=="__main__":
    if sys.argv[1:] not in ([],["--replay"]):
        raise SystemExit("use --replay or no arguments")
    if result:=validate(bool(sys.argv[1:])):
        print(json.dumps(result,indent=2))
    else:
        print("Archived hashes, paired controls, schedules and certificate identities verified.")
