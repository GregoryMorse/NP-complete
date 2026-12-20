"""Exercise the actual planner handoff and two independent proof replays."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter
from np.benchmarks.atlas25.strict import check
from np.native_sat.build import WORK, EXE, sha
from np.native_sat.route import solve, FRONT

HERE = Path(__file__).resolve().parent


def snapshot(key):
    return next(row for row in json.loads((HERE.parent/"atlas26/inputs.json").read_bytes())["instances"]
                if row["gbd"].startswith(key))


def puzzle():
    src = Path("ceed053b.cnf")
    if sha(src) != snapshot("ceed053b")["sha256"]:
        raise ValueError("unexpected instance")
    checker = WORK/("lrat-check"+EXE)
    results = dict(input=sha(src), front=sha(FRONT), checker=sha(checker), trials=[])
    with TemporaryDirectory(dir=".") as scratch:
        tmp = Path(scratch)
        proof = tmp/"proof.lrat"
        for k in range(3):
            dest = tmp/str(k)
            row = solve(src,dest,backend="none")
            results["trials"].append(row)
            if row["status"]=="UNSAT":
                if proof.exists() and sha(proof)!=row["proof_sha256"]:
                    raise ValueError("proof changed across trials")
                if not proof.exists():
                    (dest/"front/proof").rename(proof)
        if not proof.exists():
            raise ValueError("no verified refutation")
        with src.open("rb") as f:
            rows = [tuple(map(int,line.split()[:-1])) for line in f
                    if line.strip() and not line.startswith((b"c",b"p"))]
        if len(rows)!=snapshot("ceed053b")["m"]:
            raise ValueError("unexpected layout")
        with proof.open("rb") as f:
            start = perf_counter()
            results["strict"] = check(rows,f)
            results["strict_seconds"] = perf_counter()-start
        # A supplied clause ID is part of the certificate. Replace the
        # final conflict hint with an out-of-range premise.
        with proof.open("rb+") as f:
            f.seek(-1024,2)
            offset = f.tell()
            block = f.read().rstrip()
            last = block.rfind(b"\n")+1
            clause = block[last:].split()
            if clause[1]!=b"0" or len(clause)<4:
                raise ValueError("missing final conflict")
            clause[-2] = clause[0]
            f.seek(offset+last)
            f.write(b" ".join(clause)+b"\n")
            f.truncate()
        with proof.open("rb") as f:
            try:
                check(rows,f)
            except ValueError as exc:
                if str(exc)!="missing premise":
                    raise
                results["strict_rejected"] = True
            else:
                raise ValueError("corruption accepted")
        out = subprocess.run([checker,src,proof],timeout=30,capture_output=True)
        if out.returncode<0 or b"c VERIFIED" in out.stdout.splitlines():
            raise ValueError("invalid failure on corrupted LRAT")
        results["lrat_rejected"] = True
        off = subprocess.run([FRONT,"--lrat","--no-planning",src,tmp/"off"],capture_output=True,timeout=10)
        if off.returncode or b"s UNKNOWN" not in off.stdout or (tmp/"off").stat().st_size:
            raise ValueError("unexpected disabled control")
        results["disabled"] = "UNKNOWN"
    return results


if __name__=="__main__":
    print(json.dumps(puzzle(),indent=2))
