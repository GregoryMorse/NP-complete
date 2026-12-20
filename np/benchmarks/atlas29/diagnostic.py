"""Post-score replay on the unlabelled horizon-42 input, outside the panel."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

from np.benchmarks.atlas08.panel import cnf
from np.benchmarks.atlas25.strict import check
from np.benchmarks.atlas26.replay import clauses
from np.native_sat import route
from np.native_sat.build import sha
from .horizon import WIDE


def probe():
    inputs = json.loads(Path("inputs.json").read_bytes())
    plan = json.loads(Path("freeze.json").read_bytes())
    case, = [c for c in inputs["instances"] if c["gbd"].startswith("65a5bf72")]
    src = cnf(case["gbd"])
    checker = route.checker(True)
    if (case["result"] != "unknown" or sha(src) != case["sha256"]
            or sha(route.FRONT) != plan["binaries"]["27"] or sha(checker) != plan["binaries"]["lrat"]):
        raise ValueError("unexpected input or reference binary")
    front = WIDE/"np/tmp/native-sat-v1/atlas-front"
    data = dict(gbd=case["gbd"], input=sha(src), release=sha(route.FRONT),
                expanded=sha(front), checker=sha(checker), trials=[])
    with TemporaryDirectory(dir=".") as scratch:
        tmp = Path(scratch)
        data["control"] = route.solve(src,tmp/"old",backend="none",front_ms=1000)
        if data["control"]["status"] != "UNKNOWN":
            raise ValueError("unexpected control result")
        route.BINARIES["front"] = front
        for i in range(3):
            dest = tmp/str(i)
            row = route.solve(src,dest,backend="none",front_ms=1000)
            data["trials"].append(row)
            if row["status"] != "UNSAT" or row["proof_sha256"] != data["trials"][0]["proof_sha256"]:
                raise ValueError("inconsistent experiment")
        proof = dest/"front/proof"
        rows = clauses(src, case)
        with proof.open("rb") as stream:
            start = perf_counter()
            data["strict"] = check(rows, stream)
            data["strict_seconds"] = perf_counter()-start
        # Invalid last hint, referring to the very clause being proved.
        with proof.open("rb+") as f:
            f.seek(-1024, 2)
            offset = f.tell()
            block = f.read().rstrip()
            last = block.rfind(b"\n")+1
            clause = block[last:].split()
            if len(clause)<4 or clause[1]!=b"0":
                raise ValueError("missing final conflict")
            clause[-2] = clause[0]
            f.seek(offset+last)
            f.write(b" ".join(clause)+b"\n")
            f.truncate()
        with proof.open("rb") as stream:
            try:
                check(rows, stream)
            except ValueError as exc:
                if str(exc) != "missing premise":
                    raise
                data["strict_rejected"] = True
            else:
                raise ValueError("accepted corrupt proof")
        out = subprocess.run([checker,src,proof],timeout=45,capture_output=True)
        if out.returncode<0 or b"c VERIFIED" in out.stdout.splitlines():
            raise ValueError("invalid result for corrupted LRAT")
        data["lrat_rejected"] = True
    return data


if __name__ == "__main__":
    print(json.dumps(probe(),indent=2))
