"""Retired large-input ablation. Use a clean Linux diagnostic directory."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import time

from .probes import BIG, BIN, CASES, HERE, LIMIT, ROOT, TUNING, base, launch, sha


def run(item):
    index, (mode, flags) = item
    cpu = 44 + index
    result = launch((BIG, mode, "", cpu))
    entry = dict(flags=flags, solve=result)
    if result["status"] == "UNSAT_REPORTED":
        path = ROOT / f"{BIG}-{mode}.proof"
        decoded = path.with_suffix(".lrat")
        with path.open("rb") as src, decoded.open("xb") as dst:
            t = time.monotonic()
            subprocess.run(["taskset", "-c", str(cpu), "./decode", str(CASES[BIG]["m"])],
                           stdin=src, stdout=dst, timeout=120, check=True)
            entry["decode_s"] = time.monotonic()-t
        entry.update(binary_sha256=sha(path), decoded_sha256=sha(decoded),
                     decoded_bytes=decoded.stat().st_size)
        entry["check"] = launch((BIG, mode, "default", cpu))
    return entry


if __name__ == "__main__":
    ROOT.mkdir(exist_ok=True)
    machine = int(Path("/proc/meminfo").read_text().split("MemTotal:")[1].split()[0])*1024
    if 2*(len(TUNING)*LIMIT+2_000_000_000) > machine:
        raise RuntimeError("aggregate cap exceeds half host")
    binaries = {BIN[k].name: sha(BIN[k]) for k in ("cadical","lrat")}
    frozen = json.loads((HERE/"long_freeze.json").read_bytes())["binaries"]
    if any(v != frozen[k] for k, v in binaries.items()):
        raise RuntimeError("binary mismatch")
    if sha(base.cnf(CASES[BIG]["gbd"])) != CASES[BIG]["sha256"]:
        raise RuntimeError("input mismatch")
    with ThreadPoolExecutor(len(TUNING)) as pool:
        trials = list(pool.map(run, enumerate(TUNING.items())))
    base.save(Path("tuning.json"), dict(binaries=binaries, input=CASES[BIG], trials=trials))
