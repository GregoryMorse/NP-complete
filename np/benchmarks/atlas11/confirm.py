"""Rebuild just the clique-Hall certificates and recover k, outside scoring."""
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


def confirm(shard):
    root = run.HERE
    lock = root / f"inputs{shard}.json"
    archive = json.loads((run.base.WORK / f"results11-{shard}.json").read_bytes())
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
        if r.get("stage") == "front" and r.get("path") == "clique-hall":
            hits.setdefault(r["gbd"], []).append(r)
    evidence = []
    for gbd, rows in sorted(hits.items()):
        src = cnf(gbd)
        if sha(src) != inputs[gbd]["sha256"]:
            raise ValueError("input changed")
        with tempfile.TemporaryDirectory() as work:
            path = Path(work)
            status, _, stats = route.attempt("front", src, path, perf_counter()+10, 0)
            if status != "UNSAT" or stats["path"] != "clique-hall":
                raise ValueError("failed to reproduce the original proof")
            proof = path / "proof"
            digest = sha(proof)
            size = proof.stat().st_size
            if any((r["sha256"],r["proof_bytes"]) != (digest,size) for r in rows):
                raise ValueError("proof mismatch")
            verify_lrat(src, proof, timeout=60)
            k = stats["clique"]-1
            with proof.open("rb") as f:
                steps = sum(1 for _ in f)
            if steps != stats["proof_steps"] or 3*steps != 11*k**3 - 6*k**2 - 2*k:
                raise ValueError("prefix addition count mismatch")
            evidence.append(dict(gbd=gbd,k=k,steps=steps,proof_bytes=size,sha256=digest))
    return evidence


if __name__ == "__main__":
    print(json.dumps(confirm(int(sys.argv[1])),indent=2))
