"""Fetch only four public retired controls and check both original digests."""
from pathlib import Path
import json
from np.benchmarks.atlas08.panel import cnf, get
from np.native_sat.build import sha

HERE = Path(__file__).resolve().parent
KEYS = ("ff5170c6", "189e5991", "0a11a3dc", "b400f236")


def cases():
    archived = json.loads((HERE.parent/"atlas29/inputs0.json").read_bytes())["instances"]
    for key in KEYS:
        case, = [c for c in archived if c["gbd"].startswith(key)]
        path = cnf(case["gbd"])
        if sha(path) != case["sha256"]:
            raise ValueError("input drift")
        yield key, case, path


if __name__ == "__main__":
    for c in json.loads((HERE.parent/"atlas29/inputs0.json").read_bytes())["instances"]:
        if c["gbd"][:8] in KEYS:
            fetched = get({"gbd":c["gbd"]})
            if any(fetched[k] != c[k] for k in ("sha256","xz_sha256","m","n")):
                raise ValueError("changed download")
