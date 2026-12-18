"""Rebuild the large deterministic LRAT prefixes and verify the archived suffixes."""
import argparse
import json
import lzma
from pathlib import Path
import shutil
import subprocess
import tempfile

from np.benchmarks.atlas06.cases import cases
from np.benchmarks.blind25.data import WORK, cnf, fetch
from np.native_sat.bench import verify_lrat
from np.native_sat.build import sha
from np.native_sat.rewrite.run import BINARY

HERE = Path(__file__).resolve().parent


def require(path, digest):
    if sha(path) != digest:
        raise ValueError(f"checksum mismatch for {path}")


def replay(directory, download=False, archives=None, export=None):
    records = json.loads((directory/"results.json").read_bytes())["records"]
    inputs = {r["gbd"]: r for r in cases()}
    scanned = json.loads((directory/"final-census.json").read_bytes())
    proofs = {r["gbd"]: r for r in records if "archive" in r}
    if len(proofs) != 3:
        raise ValueError("expected three seed-0 proofs")
    for item in scanned:
        if item["gbd"] not in proofs:
            continue
        row = proofs[item["gbd"]]
        src = cnf(row["gbd"])
        locked = inputs[row["gbd"]]
        if download:
            fetch(row["gbd"], {k:v for k,v in locked.items() if k not in ("family","result")}, True)
        require(src, locked["sha256"])
        name = row["family"]
        suffix = directory/(name+".suffix.lrat")
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            root = Path(tmp)/"certificate"
            subprocess.run([BINARY, "chain", "lrat", src, root], check=True, timeout=30)
            trace = root/"prefix"
            require(trace, item["prefix_sha256"])
            require(root/"rewrite.cnf", row["cnf_sha256"])
            require(root/"blocks", row["blocks_sha256"])
            if archives:
                original = archives/row["archive"]
                require(original, row["digest"])
                with lzma.open(original) as f, suffix.open("xb") as out:
                    f.seek(item["prefix_bytes"])
                    shutil.copyfileobj(f, out)
            with trace.open("ab") as f, suffix.open("rb") as tail:
                shutil.copyfileobj(tail, f)
            require(trace, row["sha256"])
            verify_lrat(src, trace, timeout=120)
            if export:
                with trace.open("rb") as f, (export/(name+".lrat")).open("xb") as out:
                    shutil.copyfileobj(f, out)
            print(name, "verified", row["sha256"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--extract", type=Path, help="extract suffixes from original trial archives")
    parser.add_argument("--export", type=Path, help="new directory for complete verified LRAT files")
    args = parser.parse_args()
    if args.export:
        args.export.mkdir()
    replay(HERE, args.fetch, args.extract, args.export)
