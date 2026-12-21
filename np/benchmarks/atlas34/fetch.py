"""Fetch only the 18 pinned retired inputs into an isolated reproduction directory."""
import json
import lzma
import os
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from urllib.request import urlopen

from np.native_sat.build import sha

HERE = Path(__file__).parent


def fetch(case):
    key = case["gbd"]
    if not re.fullmatch("[0-9a-f]{32}", key):
        raise ValueError(key)
    target = Path(key[:8]+".cnf")
    if target.exists():
        if target.is_symlink() or sha(target) != case["sha256"]:
            raise FileExistsError(target)
        return target
    with TemporaryDirectory(dir=".") as scratch:
        tmp = Path(scratch)/"input"
        with urlopen("https://benchmark-database.de/file/"+key, timeout=140) as response:
            with lzma.open(response, "rb") as src, tmp.open("xb") as dst:
                while data := src.read(1 << 20):
                    if dst.tell()+len(data) > 400_000_000:
                        raise ValueError(f"Oversize input {key}")
                    dst.write(data)
        if sha(tmp) != case["sha256"]:
            raise ValueError(f"Digest mismatch {key}")
        os.link(tmp, target)  # Atomic, fails if another writer already published it.
    return target


if __name__ == "__main__":
    for case in json.loads((HERE/"targets.json").read_bytes()):
        print(fetch(case), flush=True)
