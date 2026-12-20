"""Replay the archived models and compare independent puzzle constraints.

Requires the downloaded CNFs, but no solver, for --replay.
"""
import json
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

from .bound import study
from .inputs import HERE, CONTROL, cases
from .measure import verify_witness
from np.native_sat.build import sha


def ensure(ok, message):
    if not ok:
        raise ValueError(message)


def circuits(executable):
    def xor(ids):
        return [tuple(x if bit else -x for x,bit in zip(ids,b))
                for b in product((0,1), repeat=len(ids)) if sum(b)%2]
    def gate(x,y,z):
        return [(x,-y,-z),(-x,y),(-x,z)]
    def test(rows):
        with tempfile.TemporaryDirectory() as folder:
            src = Path(folder)/"gates.cnf"
            src.write_bytes((f"p cnf 20 {len(rows)}\n" +
                             "".join(" ".join(map(str,c))+" 0\n" for c in rows)).encode())
            return json.loads(subprocess.check_output([executable,src], timeout=10))

    group = gate(3,1,2)+gate(4,1,2)+gate(-6,4,5)
    a = test(group+[(7,),(-7,8)])
    ensure((a["fixed"],a["and"],a["shared_inputs"],a["dag"],a["max_depth"])==(2,3,1,3,2),
           "incorrect polarity, depth or repeated input classification")
    x = xor([1,2,3])
    q = xor([9,10,11,12])
    b = test(x+q+gate(4,1,2))
    ensure((b["xor2"],b["xor3"],b["xor2_with_and2"])==(1,1,1),"missing complete parity table")
    for g in (x,q):
        for i in range(len(g)):
            row = test(g[:i]+g[i+1:]+[g[(i+1)%len(g)]])
            ensure(row["xor2"]==row["xor3"]==0,"duplicate filled a missing sign pattern")
    mux = [(-1,-2,4),(-1,2,-4),(1,3,4),(1,-3,-4)]
    ensure(test(mux)["mux_pairs"]==1,"missing conditional mux")
    for i in range(4):
        ensure(not test(mux[:i]+mux[i+1:])["mux_pairs"],"incomplete mux")


def replay():
    data = json.loads((HERE/"results.json").read_bytes())
    for key,item in cases().items():
        result = data["results"][key]
        path = Path("cases")/(key+".cnf")
        ensure(sha(path)==result["sha256"]==item["sha256"], f"{key} input mismatch")
        if "bits" in result:
            verify_witness(item,path,int(result["bits"],16))
        if "projection" in result:
            with path.open("rb") as f:
                rows = [tuple(map(int,l.split()[:-1])) for l in f
                        if l.strip() and l[:1] not in (b"p",b"c")]
            ensure(study(rows)==result["projection"], f"{key} inconsistent potentials")
            if key!=CONTROL:
                # A missing copy clause must break the syntactic witness.
                victim = next(i for i,c in enumerate(rows) if len(c)==3 and c[0]<0 and c[1]*c[2]<0)
                del rows[victim]
                try:
                    study(rows)
                except ValueError:
                    pass
                else:
                    raise ValueError(f"{key} missing copy accepted")
        print(key,"OK")


if __name__=="__main__":
    if sys.argv[1:]==["--replay"]:
        replay()
    elif sys.argv[1:]==["--circuits"]:
        circuits(Path("gates").resolve())
        print("gate controls OK")
    else:
        raise SystemExit("use --replay or --circuits")
