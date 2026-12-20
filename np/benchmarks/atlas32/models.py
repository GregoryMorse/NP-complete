"""Bundle and replay the distinct original-CNF models, ordered by digest."""
import argparse
from hashlib import sha256
import json
import lzma
from pathlib import Path

from .collect import check
from .experiment import OUT, cases, fetch, verified


def assignments(folder):
    originals = {r["gbd"][:8]: r for r in cases()}
    owners = {}
    for name in ("records", "controls"):
        for r in json.loads((folder / (name + ".json")).read_bytes())["records"]:
            if r["exit"] != 10:
                continue
            key = r["assignment"]
            case = r["id"].removeprefix("control-")[:8]
            if owners.setdefault(key, case) != case:
                raise ValueError("ambiguous witness owner")
    for key in sorted(owners):
        yield key, originals[owners[key]]


def validate(key, original, bits):
    if (len(bits) != original["n"]+1 or bits[0] or max(bits) > 1
            or sha256(bits).hexdigest() != key):
        raise ValueError("assignment mismatch")


def pack(folder):
    with lzma.open(folder / "models.xz", "xb") as out:
        for key, original in assignments(folder):
            bits = lzma.decompress((folder / (key + ".xz")).read_bytes())
            validate(key, original, bits)
            out.write(bits)


def audit(folder, full):
    count = 0
    with lzma.open(folder / "models.xz", "rb") as f:
        for key, original in assignments(folder):
            bits = f.read(original["n"] + 1)
            validate(key, original, bits)
            if full:
                try:
                    src = verified(original)
                except FileNotFoundError:
                    fetch(original)
                    src = verified(original)
                check(src, bits)
            count += 1
        if f.read(1):
            raise ValueError("extra model bytes")
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--pack", action="store_true", help="bundle newly collected files in paired/")
    parser.add_argument("--full", action="store_true", help="check the original CNFs, fetching if absent")
    args = parser.parse_args()
    folder = OUT if args.pack else Path(__file__).parent
    if args.pack:
        pack(folder)
    print("Distinct models:", audit(folder, args.full))
