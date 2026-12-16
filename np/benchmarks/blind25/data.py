"""Fetch only the 40 predeclared inputs. Retain checksums for both representations."""
import argparse
from collections import Counter
import json
import lzma
from pathlib import Path
import re
import tempfile
import time
import urllib.request

from np.native_sat.build import sha
from np.native_sat.public import MANIFEST
from np.optimality.memory import limit_memory

HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1] / "tmp" / "blind25"
SELECTION = HERE / "selection.json"
LOCK = HERE / "inputs.json"
SELECTION_HASH = "9b5cfaac2d18c77751d4abce899e40f67ef091b8979ed2e2c73c75159232eb52"
BASE = "https://benchmark-database.de/file/"


def selection():
    if sha(SELECTION) != SELECTION_HASH:
        raise ValueError("predeclared selection changed")
    panel = json.loads(SELECTION.read_bytes())
    rows = panel["instances"]
    pilot = json.loads(MANIFEST.read_bytes())["main2025"]
    families = Counter(r["family"] for r in rows)
    if (len(rows) != 40 or len(families) != 20 or set(families.values()) != {2}
            or set(families).intersection(x["family"] for x in pilot)
            or len({r["gbd"] for r in rows}) != 40
            or len({(r["family"],r["isohash"]) for r in rows}) != 40
            or any(not re.fullmatch("[0-9a-f]{32}", r["gbd"]) for r in rows)
            or Counter(r["result"] for r in rows) != {"sat":20,"unsat":20}):
        raise ValueError("invalid blind selection")
    return panel


def copy_stream(stream, dst, limit):
    n = 0
    with dst.open("xb") as f:
        while block := stream.read(1024**2):
            n += len(block)
            if n > limit:
                raise ValueError("file exceeds size budget")
            f.write(block)


def cnf(gbd):
    return WORK/"inputs"/(gbd+".cnf")


def fetch(gbd, expected, download):
    path = cnf(gbd)
    archive = path.with_suffix(".cnf.xz")
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        if not archive.exists():
            if not download:
                raise FileNotFoundError("use --fetch for missing public inputs")
            current = Path(tmp)/"download"
            with urllib.request.urlopen(BASE+gbd, timeout=100) as stream:
                copy_stream(stream, current, 256_000_000)
        else:
            current = archive
        compressed_sha = sha(current)
        if expected and expected["xz_sha256"] != compressed_sha:
            raise ValueError("archive checksum mismatch")
        if not path.exists():
            raw = Path(tmp)/"instance"
            with lzma.open(current) as src:
                copy_stream(src, raw, 1_000_000_000)
        else:
            raw = path
        with raw.open("rb") as f:
            header = next(line for line in f if line.startswith(b"p ")).split()
        if len(header) != 4 or header[:2] != [b"p", b"cnf"]:
            raise ValueError("invalid DIMACS header")
        record = dict(gbd=gbd, xz_sha256=compressed_sha, xz_bytes=current.stat().st_size,
                      sha256=sha(raw), bytes=raw.stat().st_size, n=int(header[2]), m=int(header[3]))
        if expected and record != expected:
            raise ValueError("DIMACS checksum mismatch")
        if current != archive:
            current.rename(archive)
        if raw != path:
            raw.rename(path)
        return record


def locked():
    index = json.loads(LOCK.read_bytes())
    if (index["selection_sha256"] != SELECTION_HASH or index["source"] != BASE
            or [e["gbd"] for e in index["instances"]] != [e["gbd"] for e in selection()["instances"]]):
        raise ValueError("inventory differs from predeclared panel")
    return index["instances"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--initialize", action="store_true", help="create the original lock once")
    args = parser.parse_args()
    limit_memory(1800)
    items = selection()["instances"]
    if args.initialize and LOCK.exists():
        raise FileExistsError("lock already exists")
    previous = [None]*len(items) if args.initialize else locked()
    found = []
    errors = []
    for i, (case, expected) in enumerate(zip(items, previous, strict=True), 1):
        for retry in range(3):
            try:
                entry = fetch(case["gbd"], expected, args.fetch)
                found.append(entry)
                print(i, case["family"], entry["bytes"], flush=True)
                break
            except OSError as exc:
                print(i, exc, flush=True)
                if retry == 2:
                    errors.append(case["gbd"])
                else:
                    time.sleep(2**retry)
    if errors:
        raise RuntimeError(f"unavailable inputs {errors}")
    if args.initialize:
        with LOCK.open("x", encoding="ascii", newline="\n") as f:
            json.dump(dict(selection_sha256=SELECTION_HASH, source=BASE, instances=found), f, indent=2)
            f.write("\n")


if __name__ == "__main__":
    main()
