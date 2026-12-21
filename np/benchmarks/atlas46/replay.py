"""Recheck one archived ASCII LRAT or its compressed .xz copy."""

import argparse
import json
import lzma
import shutil
import tempfile
from pathlib import Path

from np.benchmarks.atlas33.strict import check
from np.benchmarks.blind25.data import cnf
from np.native_sat.bench import verify_lrat
from np.native_sat.build import sha

from .circuit import rows


def replay(width, source):
    receipt = json.loads(Path(__file__).with_name(f"product{width}.json").read_bytes())
    original = rows(receipt["index"])
    with tempfile.TemporaryDirectory(dir=".") as name:
        proof = source
        if source.suffix == ".xz":
            proof = Path(name) / "proof.lrat"
            with lzma.open(source, "rb") as f, proof.open("wb") as out:
                shutil.copyfileobj(f, out)
        if proof.stat().st_size != receipt["bytes"] or sha(proof) != receipt["proof"]:
            raise ValueError("trace differs from receipt")
        verify_lrat(cnf(receipt["gbd"]), proof, timeout=120)
        with proof.open("rb") as f:
            checked = check(original, len(original), f)
        if checked != receipt["checked"]:
            raise ValueError("replay counts differ")
        print(width, receipt["proof"], checked)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int, choices=(13, 16))
    parser.add_argument("proof", type=Path)
    ns = parser.parse_args()
    replay(ns.width, ns.proof)
