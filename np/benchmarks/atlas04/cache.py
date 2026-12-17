"""Populate the common cache using the published 0.4 hashes. Run once before replay."""
import json
import lzma
from pathlib import Path
import tempfile
from urllib.request import urlopen

from np.benchmarks.blind25 import data
from np.native_sat.public import MANIFEST
from .report import populations, require


def prepare_large(row):
    """Stream larger archives within the exact pinned sizes before ordinary validation."""
    gbd = row["gbd"]
    xz, raw = row["xz_bytes"], row["bytes"]
    if not (0 < xz <= 2_000_000_000 and 0 < raw <= 8_000_000_000):
        raise ValueError("locked file exceeds size budget")
    path = data.cnf(gbd)
    archive = path.with_suffix(".cnf.xz")
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        packed = archive if archive.exists() else Path(tmp)/"source"
        if packed != archive:
            with urlopen(data.BASE + gbd, timeout=100) as stream:
                data.copy_stream(stream, packed, xz)
        require(packed.stat().st_size == xz and data.sha(packed) == row["xz_sha256"], "archive changed")
        if not path.exists():
            expanded = Path(tmp)/"expanded"
            with lzma.open(packed) as stream:
                data.copy_stream(stream, expanded, raw)
            require(expanded.stat().st_size == raw and data.sha(expanded) == row["sha256"],
                    "DIMACS changed")
            expanded.rename(path)
        if packed != archive:
            packed.rename(archive)


def main():
    regression, fresh = populations()
    locked = {x["gbd"]: x for x in data.locked()}
    pilot = {x["gbd"]: x["sha256"] for x in json.loads(MANIFEST.read_bytes())["main2025"]}
    for suite, item in regression + fresh:
        gbd = item["gbd"]
        expected = locked.get(gbd)
        if suite == "fresh":
            expected = {k: v for k, v in item.items() if k not in ("result", "family")}
            if expected["bytes"] > 1_000_000_000 or expected["xz_bytes"] > 256_000_000:
                prepare_large(expected)
        record = data.fetch(gbd, expected, True)
        if suite == "pilot":
            require(record["xz_sha256"] == pilot[gbd], "pilot archive changed")
        require(record["sha256"] == item["sha256"], "wrong input")
        print(suite, gbd, record["bytes"], flush=True)


if __name__ == "__main__":
    main()
