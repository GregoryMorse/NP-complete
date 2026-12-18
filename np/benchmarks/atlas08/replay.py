"""Rebuild the adaptive prefix, join the recorded CDCL suffix, check original CNF."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from np.benchmarks.atlas06.cases import cases
from np.native_sat.build import sha
from np.benchmarks.blind25.data import WORK, cnf, fetch
from np.native_sat.bench import verify_lrat
from np.native_sat.rewrite.run import BINARY, solve

HERE = Path(__file__).resolve().parent
NAME = "relativized-pigeon-hole"


def require(path, digest):
    if sha(path) != digest:
        raise ValueError(f"checksum mismatch for {path}")


def replay(download=False, extract=False):
    locked = next(c for c in cases() if c["family"] == NAME)
    if download:
        fetch(locked["gbd"], {k:v for k,v in locked.items() if k not in ("family","result")}, True)
    src = cnf(locked["gbd"])
    require(src, locked["sha256"])
    data = json.loads((HERE/"final-retired.json").read_bytes())
    row = next(r for r in data if r["family"] == NAME and r["mode"] == "auto" and r["seed"] == 0)
    item = next(r for r in json.loads((HERE/"final-census.json").read_bytes()) if r["family"] == NAME)
    suffix = HERE/(NAME+".suffix.lrat")
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        root = Path(tmp)/"candidate"
        subprocess.run([BINARY, "adaptive", "lrat", src, root], check=True, timeout=30)
        trace = root/"prefix"
        require(trace, item["prefix_sha256"])
        require(root/"rewrite.cnf", item["cnf_sha256"])
        if extract:
            trial = Path(tmp)/"trial"
            solve(src, trial, "auto", "cadical", seconds=3)
            require(trial/"proof", row["sha256"])
            with (trial/"proof").open("rb") as f, suffix.open("xb") as out:
                f.seek(item["prefix_bytes"])
                shutil.copyfileobj(f, out)
        with trace.open("ab") as f, suffix.open("rb") as tail:
            shutil.copyfileobj(tail, f)
        require(trace, row["sha256"])
        verify_lrat(src, trace, timeout=120)
        print(NAME, "verified", row["sha256"])


def hits(shard, download=False):
    """Regenerate the four non-stock hits after scoring, with relaxed timing."""
    from .panel import get
    base = HERE if (HERE/f"inputs{shard}.json").exists() else WORK
    cases = json.loads((base/f"inputs{shard}.json").read_bytes())["instances"]
    scores = json.loads((base/f"results{shard}.json").read_bytes())["records"]
    for row in scores:
        if row["engine"]!="atlas" or row["stage"] not in ("applied","front"):
            continue
        case = next(c for c in cases if c["gbd"]==row["gbd"])
        if download and get({k:case[k] for k in ("family","filename","gbd","result","isohash")})!=case:
            raise ValueError("input mismatch")
        src = cnf(case["gbd"])
        require(src, case["sha256"])
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            root = Path(tmp)/"trial"
            mode = "adaptive" if row["stage"]=="applied" else "auto"
            trial = solve(src,root,mode,"cadical",seconds=10,screen_ms=3000,emit_ms=3000)
            if trial["status"]!=row["status"] or trial.get("stage")!=row["stage"]:
                raise ValueError(f"route mismatch for {row['family']}")
            if row["status"]=="SAT":
                # The timed hash covers stdout including nondeterministic microsecond counters.
                # This canonical witness was recorded separately, after the panel closed.
                model = (root/"answer").read_bytes().splitlines()
                witness = b"".join(l+b"\n" for l in model if l.startswith(b"v "))
                if (row["family"]!="lights-out" or sha256(witness).hexdigest()!=
                        "371102baca9033261569c700aee0806e4899e15bb8ffe42c5fe208c7f3bb031b"):
                    raise ValueError("unexpected witness")
                print(row["family"],"replay model",sha256(witness).hexdigest())
            else:
                if trial["sha256"]!=row["sha256"]:
                    raise ValueError(f"certificate mismatch for {row['family']}")
                print(row["family"],trial["certificate"],trial["sha256"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--extract", action="store_true", help="create a missing suffix from the frozen build")
    parser.add_argument("--panel", type=int, choices=[0,1], help="recheck structural hits on this panel shard")
    args = parser.parse_args()
    if args.panel is None:
        replay(args.fetch, args.extract)
    else:
        hits(args.panel, args.fetch)
