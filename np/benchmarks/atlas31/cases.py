"""Reconstruct the 25 misses of 2.7 + CaDiCaL in the archived broad sample."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path

HERE = Path(__file__).parent
PANEL = HERE.parent/"atlas29"


def cases():
    rows = json.loads((PANEL/"inputs0.json").read_bytes())["instances"]
    trials = json.loads((PANEL/"measurements0.json").read_bytes())["trials"]
    arm = {t["gbd"]:t for t in trials if t["arm"]=="27-cadical"}
    broad = [r for r in rows if r["stratum"]=="broad"]
    misses = [r for r in broad if arm[r["gbd"]]["status"] in ("TIMEOUT","OOM")]
    if len(broad)!=32 or len(misses)!=25:
        raise ValueError("unexpected population")
    return misses


def cnf(row):
    return HERE.parents[1]/"tmp"/"blind25"/"inputs"/(row["gbd"]+".cnf")


def fetch(row):
    from np.benchmarks.atlas08.panel import get
    r = get({"gbd":row["gbd"]})
    if any(r[k]!=row[k] for k in ("sha256","xz_sha256","m","n")):
        raise ValueError("input drift")
    return r["gbd"]


def verified(row):
    import hashlib
    path = cnf(row)
    with path.open("rb") as f:
        if hashlib.file_digest(f,"sha256").hexdigest()!=row["sha256"]:
            raise ValueError(path.name)
    return path


if __name__=="__main__":
    with ThreadPoolExecutor(max_workers=3) as pool:
        for key in pool.map(fetch,cases()):
            print(key,flush=True)
