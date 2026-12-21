"""Retired rank regression. Run in a scratch checkout with the study 36 cache."""
import argparse
import json
from pathlib import Path
from random import Random
import select
import subprocess
import tempfile
from time import perf_counter
from unittest.mock import patch

from np.benchmarks.atlas36.run import INPUTS, WORK, check, clauses, route, sha, sources
from np.tests.test_native_frontend import encode

BASELINE = "744ee6a61d38ba257b3abb51bac762df4f531974ca70b93f74159bf3cc2b0e19"
SEEDS = (187, 188, 189)


def replay(src, case, path):
    start = perf_counter()
    with path.open("rb") as stream:
        counts = check(clauses(src,case), case["m"], stream)
    return dict(**counts,seconds=perf_counter()-start,gbd=case["gbd"])


def trial(src,case,arm,exe,seen):
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        dest=Path(tmp)/"run"
        with patch.dict(route.BINARIES,front=exe):
            row=route.solve(src,dest,backend="none",front_ms=100,seconds=8,
                            proof_ms=0 if arm=="off" else 1000)
        stats=row["stages"][0]["stats"]
        item=dict(gbd=case["gbd"], arm=arm, status=row["status"],seconds=row["seconds"],
                  path=stats.get("path"), grants=[k for k in stats if k.endswith("_extension")])
        if row["status"] in ("UNKNOWN","TIMEOUT"):
            if (dest/"front").exists():
                raise RuntimeError("uncommitted output survived")
            return item
        if row["status"].lower()!=case["result"]:
            raise RuntimeError("incorrect answer")
        item["check_seconds"]=row["check_seconds"]
        if row["status"]=="UNSAT":
            digest=row["proof_sha256"]
            item.update(sha256=digest,steps=stats["proof_steps"],size=row["trace_bytes"])
            if digest not in seen:
                seen[digest]=replay(src,case,dest/"front/proof")
            if seen[digest]["gbd"]!=case["gbd"]:
                raise RuntimeError("unexpected proof reuse")
        return item


def measure(src,case,seen):
    # Direct timing captures the first flushed line, including process
    # startup. No decision on acceptance depends on this diagnostic.
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        proof=Path(tmp)/"proof"
        start=perf_counter()
        with subprocess.Popen([route.FRONT,"--lrat",src,proof],stdout=subprocess.PIPE) as proc:
            try:
                if not select.select([proc.stdout],[],[],8)[0]:
                    raise TimeoutError("no response")
                first=proc.stdout.readline()
                arrived=perf_counter()-start
                rest=proc.communicate(timeout=8)[0]
            finally:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait()
        elapsed=perf_counter()-start
        marker=first.rstrip()==b"c proof-ready"
        result=dict(status=proc.returncode, seconds=elapsed, ready=arrived if marker else None)
        if proc.returncode==0 and not marker and proof.stat().st_size==0:
            return result
        if proc.returncode!=20 or not marker or case["result"]!="unsat":
            raise ValueError(f"unverified outcome {first!r}")
        fields=next(x for x in rest.decode().splitlines() if x.startswith("c path ")).split()[1:]
        values=dict(zip(fields[::2],fields[1::2],strict=True))
        if values["path"]!="prefix-hall":
            raise ValueError("unexpected route")
        result.update({k:int(values[k]) for k in ("layout_us","cover_us","nodes","rank",
                       "inputs","columns","proof_steps","solve_us")})
        start=perf_counter()
        route.verify_lrat(src,proof,timeout=120)
        digest=sha(proof)
        result.update(sha256=digest,size=proof.stat().st_size,verify_and_hash=perf_counter()-start)
        if digest not in seen:
            seen[digest]=replay(src,case,proof)
        return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline",type=Path)
    opt=parser.parse_args()
    prior=opt.baseline.resolve(strict=True)
    if sha(prior)!=BASELINE:
        raise ValueError("baseline changed")
    seen={}
    data=dict(front=sha(route.FRONT), prior=BASELINE, manifest=sha(INPUTS),
              controller=sha(Path(route.__file__)), checker=sha(WORK/"lrat-check"),
              trials=[], variants=[], replay=seen)
    pool=list(sources())
    rand=Random(187)
    for rep in range(3):
        rand.shuffle(pool)
        for case,src in pool:
            arms=["32","33"]
            if case["family"]=="independent-set":
                arms.append("off")
            rand.shuffle(arms)
            for arm in arms:
                item=trial(src,case,arm,prior if arm=="32" else route.FRONT,seen)
                data["trials"].append(dict(**item,repeat=rep))
        print("repeat",rep,"complete",flush=True)
    with Path("paired.json").open("x") as f:
        json.dump(data,f,indent=2)
        f.write("\n")
    for case,src in sorted(pool,key=lambda a:a[0]["gbd"]):
        if case["family"]!="independent-set":
            continue
        for seed in (None,*SEEDS):
            with tempfile.TemporaryDirectory(dir=WORK) as tmp:
                path=src
                if seed is not None:
                    path=Path(tmp)/"shuffled.cnf"
                    path.write_bytes(encode(case["n"],list(clauses(src,case)),seed))
                item=dict(gbd=case["gbd"],seed=seed,input_sha256=sha(path))
                item["trial"]=trial(path,case,"33",route.FRONT,seen)
                item["direct"]=measure(path,case,seen)
                data["variants"].append(item)
                print(case["gbd"][:8],seed,item["trial"]["status"],
                      item["direct"]["ready"],flush=True)
    with Path("results.json").open("x") as f:
        json.dump(data,f,indent=2)
        f.write("\n")


if __name__=="__main__":
    main()
