"""Reproduce the deduplicated colour and odd-order residual records."""
import json
from pathlib import Path
import subprocess
import sys

from pair_audit import retired, sha


def run(binary, cache, out):
    data, residuals = {}, {}
    for case in retired():
        key = case["gbd"]
        src = cache / (key + ".cnf")
        if not src.is_file():
            src = cache / (key[:8] + ".cnf")
        if sha(src) != case["sha256"]:
            raise ValueError(f"{key} input mismatch")
        rec = json.loads(subprocess.check_output([binary, src], timeout=60))
        data[key] = rec
        if rec["rounds"][-1][3]:
            residuals[key] = json.loads(subprocess.check_output([binary, src, "--odd"], timeout=60))
    for name, result in (("pair_colours", data), ("pair_odd", residuals)):
        target = out / (name + ".json")
        with target.open("x", encoding="ascii", newline="\n") as f:
            print(json.dumps(result, separators=(",", ":")), file=f)
        print(name, sha(target))


if __name__ == "__main__":
    run(*(Path(p).resolve(strict=True) for p in sys.argv[1:]))
