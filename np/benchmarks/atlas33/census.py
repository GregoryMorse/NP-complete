"""Inspect readiness markers across the draw and clause widths in the four target families."""
import json
from pathlib import Path
import subprocess

from . import run


def inspect(case):
    src = run.cnf(case["gbd"])
    if run.sha(src) != case["sha256"]:
        raise ValueError("input drift")
    name = case["family"]
    mode = "sample"
    if name == "graph-isomorphism":
        mode = "gi"
    elif name in ("fpga-routing", "tseitin-formulas", "relativized-pigeon-hole"):
        mode = "width"
    lines = subprocess.check_output(["./census", src, mode], timeout=60, text=True).splitlines()
    marker = lines.pop(0).split()[1] if lines and lines[0].startswith("c ") else None
    record = dict(gbd=case["gbd"], marker=marker)
    if mode != "sample":
        nums = list(map(int, lines.pop(0).split()))
        record["widths"] = dict(zip(nums[::2], nums[1::2], strict=True))
        if sum(record["widths"].values()) != case["m"]:
            raise ValueError("mismatch")
    if mode == "gi":
        record["support"] = json.loads(lines.pop(0))
    if lines:
        raise ValueError("unexpected probe output")
    return record


if __name__ == "__main__":
    if run.identity() != json.loads(run.PLAN.read_bytes()):
        raise RuntimeError("original plan changed")
    raw = json.loads(run.OUT.read_bytes())
    lock = json.loads(run.LOCK.read_bytes())
    if raw["lock"] != run.sha(run.LOCK) or lock["plan"] != run.sha(run.PLAN):
        raise ValueError("unrecognized receipts")
    print(json.dumps(dict(measurements=run.sha(run.OUT), probe=run.sha(Path("census")),
                          records=[inspect(case) for case in lock["instances"]]), indent=2))
