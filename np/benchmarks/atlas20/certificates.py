"""Recreate portable text LRAT certificates for the three new submissions."""
import argparse
import json
from pathlib import Path
import tempfile
from time import perf_counter
from zipfile import ZipFile, ZIP_DEFLATED

from np.benchmarks.atlas08.panel import BASE, cnf, get
from np.native_sat import route

HERE = Path(__file__).parent


def bundle(dest):
    inputs = json.loads((HERE/"transferinputs.json").read_bytes())["instances"]
    scores = json.loads((HERE/"transfer.json").read_bytes())["trials"]
    files = {}
    notes = ["Atlas component-Hall proofs", "",
             "Download each original XZ file and decompress it to the indicated CNF.",
             "Check both hashes, then run the command with lrat-check from drat-trim.",
             "Each replay should report c VERIFIED. The CNFs are distributed separately."]
    for row in inputs:
        key = row["gbd"][:8]
        src = cnf(row["gbd"])
        if not src.exists():
            get(dict(gbd=row["gbd"]))
        if route.sha(src)!=row["sha256"]:
            raise ValueError(f"{key} input mismatch")
        with tempfile.TemporaryDirectory() as name:
            d = Path(name)
            status, _, info = route.attempt("front",src,d,perf_counter()+30,0)
            if status!="UNSAT" or info["path"]!="component-hall":
                raise ValueError(f"{key} route changed")
            proof = d/"proof"
            route.verify_lrat(src,proof,timeout=60)
            digest = route.sha(proof)
            recorded = {t["proof_sha256"] for t in scores if t["key"]==key and t["verified"]}
            if recorded!={digest}:
                raise ValueError(f"{key} certificate mismatch")
            files[key+".lrat"] = proof.read_bytes()
            notes.extend(["",row["filename"],BASE+row["gbd"],
                          f"{row['sha256']}  {key}.cnf",f"{digest}  {key}.lrat",
                          f"lrat-check {key}.cnf {key}.lrat"])
    with ZipFile(dest,"x",compression=ZIP_DEFLATED) as out:
        out.writestr("README.txt","\n".join(notes)+"\n")
        for path, data in files.items():
            out.writestr(path,data)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive",type=Path)
    bundle(parser.parse_args().archive)
