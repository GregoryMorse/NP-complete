"""Audit successful binary solver outputs against the original text proofs."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

from .probes import BIN, ROOT, SMALL, BIG, CASES, launch, sha


def convert(key, mode, old):
    name = f"{key}-{mode}"
    proof = ROOT/f"{name}.proof"
    lrat = mode.startswith("cadical")
    count = CASES[key]["m"] if lrat else 0
    digest = hashlib.sha256()
    size = 0
    target = proof.with_suffix(".lrat")
    start = time.monotonic()
    with proof.open("rb") as f:
        if lrat:
            with target.open("xb") as out:
                subprocess.run(["./decode",str(count)], stdin=f, stdout=out, check=True, timeout=300)
            elapsed = time.monotonic()-start
            size = target.stat().st_size
            text_hash = sha(target)
        else:
            with subprocess.Popen(["./decode","0"],stdin=f,stdout=subprocess.PIPE) as p:
                while data := p.stdout.read(1<<20):
                    digest.update(data)
                    size += len(data)
                if p.wait():
                    raise RuntimeError(name)
            elapsed = time.monotonic()-start
            text_hash = digest.hexdigest()
    original = next(t for t in old if t["key"]==key and t["mode"]==mode.split("-bin")[0]
                    and t["action"]=="solve")
    if (text_hash,size) != (original["sha256"],original["bytes"]):
        raise ValueError((name,text_hash,size,original["sha256"]))
    return dict(binary_sha256=sha(proof), decoded_sha256=text_hash, bytes=proof.stat().st_size,
                decoded_bytes=size, conversion_s=elapsed)


def audit():
    old = json.loads(Path(__file__).with_name("diagnostics.json").read_bytes())["trials"]
    for key, mode in [(SMALL,"cadical-lrat-bin"), (SMALL,"ae-bin"), (SMALL,"kissat-bin"),
                      (BIG,"ae-bin"), (BIG,"ae-bin-drop")]:
        name = f"{key}-{mode}"
        if (ROOT/f"{name}.digest").exists():
            continue
        result = json.loads((ROOT/f"{name}-solve.json").read_bytes())
        if result["status"] != "UNSAT_REPORTED":
            raise ValueError(name)
        data = convert(key, mode, old)
        (ROOT/f"{name}.digest").write_text(json.dumps(data))
        print(name,data,flush=True)
        if mode.startswith("cadical"):
            launch((key, mode, "default", 54))


def collect():
    records = [json.loads(p.read_bytes()) for p in sorted(ROOT.glob("*-bin*.json"))]
    digests = {p.stem:json.loads(p.read_bytes()) for p in sorted(ROOT.glob("*.digest"))}
    if len(records)!=15 or len(digests)!=5:
        raise ValueError("incomplete controls")
    return dict(trials=records, proofs=digests, binaries={k:sha(BIN[k]) for k in
                ("cadical","ae","kissat","drat","lrat")})


if __name__ == "__main__":
    if sys.argv[1:]==["collect"]:
        print(json.dumps(collect(),indent=2))
    else:
        audit()
