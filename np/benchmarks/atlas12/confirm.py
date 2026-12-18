"""Recheck the incremental proofs and probe one shared miss outside scoring."""
import json
from pathlib import Path
import sys
import tempfile
from time import perf_counter

from np.benchmarks.atlas08.panel import cnf
from np.native_sat import route
from np.native_sat.bench import checker, verify_lrat
from np.native_sat.build import sha
from . import run
from collections import Counter


def confirm(shard):
    root = run.HERE
    lock = root / f"inputs{shard}.json"
    archive = json.loads((run.base.WORK / f"results12-{shard}.json").read_bytes())
    env = archive["environment"]
    freeze = root / "freeze.json"
    if env["inputs"] != sha(lock) or env["freeze"] != sha(freeze) or env["shard"] != shard:
        raise ValueError("configuration or input lock changed")
    binaries = json.loads(freeze.read_bytes())["binaries"]
    if sha(route.FRONT) != binaries["atlas-front"] or sha(checker(True)) != binaries["lrat-check"]:
        raise ValueError("binary mismatch")
    inputs = {x["gbd"]: x for x in json.loads(lock.read_bytes())["instances"]}
    hits = {}
    for r in archive["records"]:
        if r.get("stage") == "front" and r.get("path") in {"modular","twin-hall"}:
            hits.setdefault(r["gbd"], []).append(r)
    evidence = []
    for gbd, rows in sorted(hits.items()):
        src = cnf(gbd)
        if sha(src) != inputs[gbd]["sha256"]:
            raise ValueError("input changed")
        with tempfile.TemporaryDirectory() as work:
            path = Path(work)
            status, _, stats = route.attempt("front", src, path, perf_counter()+10, 0)
            if status != "UNSAT" or stats["path"] != rows[0]["path"]:
                raise ValueError("failed to reproduce the original proof")
            proof = path / "proof"
            digest = sha(proof)
            size = proof.stat().st_size
            if any((r["sha256"],r["proof_bytes"]) != (digest,size) for r in rows):
                raise ValueError("proof mismatch")
            verify_lrat(src, proof, timeout=60)
            with proof.open("rb") as f:
                steps = sum(1 for _ in f)
            if steps != stats["proof_steps"]:
                raise ValueError("addition count mismatch")
            evidence.append(dict(gbd=gbd,steps=steps,proof_bytes=size,sha256=digest,
                                 path=stats["path"],modulus=stats["modulus"],groups=stats["groups"],
                                 columns=stats["columns"],twins=stats["twins"],hall=stats["hall"]))
    # Post hoc option check. Keep these records out of the matched trials.
    for gbd,c in inputs.items():
        if not gbd.startswith("32e344a5"):
            continue
        src=cnf(gbd)
        if sha(src)!=c["sha256"]:
            raise ValueError("input changed")
        with src.open() as f:
            widths=Counter(len(line.split())-1 for line in f if line.strip() and line[0] not in "cp")
        with tempfile.TemporaryDirectory() as work:
            path=Path(work)
            start=perf_counter()
            status,end,stats=route.attempt("front",src,path,start+1,0,options=("--parity-core",))
            probe=dict(gbd=gbd,option="--parity-core",widths=dict(widths),seconds=end-start,status=status)
            if status=="UNSAT":
                if c["result"]!="unsat":
                    raise ValueError("wrong answer")
                proof=path/"proof"
                check=perf_counter()
                verify_lrat(src,proof,timeout=60)
                probe.update(steps=stats["proof_steps"],core=stats["core_rows"],sha256=sha(proof),
                             proof_bytes=proof.stat().st_size,check_s=perf_counter()-check)
            evidence.append(probe)
    return evidence


if __name__ == "__main__":
    print(json.dumps(confirm(int(sys.argv[1])),indent=2))
