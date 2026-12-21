"""Retired comparison of the frozen 3.3 and 3.4 structural frontends."""
from pathlib import Path
import json
from random import Random
import select
import subprocess
import tempfile
from time import perf_counter

from np.benchmarks.atlas08.panel import cnf, get
from np.benchmarks.atlas37.run import WORK, clauses, encode, replay, route, sha, trial

HERE = Path(__file__).resolve().parent
OLD = "841190da29b22b0e6a27a0a40a695268d85d292424e0de4df646745b6be54ba5"
NEW = "0bca8a9c6064723594daabe713e5f296c594b8de61532b565f38ee32a84e49d6"
CHECKER = "bcfd9e63b3a05ded7198875dd31e7f5aaa6fb122d8dc133cdd06507b66520cb9"
CONTROL = "5eb4b5314d3a187d183ea5d9db6215d6787ed4fa992b0ddc4a4c1f745fe444f7"
HARD = {"46d75199", "a6ed647f", "a917b02a"}


def binaries():
    prior = Path("prior-front").resolve(strict=True)
    for path, digest in [(prior, OLD), (route.FRONT, NEW), (Path(route.__file__), CONTROL),
                         (WORK / "lrat-check", CHECKER)]:
        if sha(path) != digest:
            raise ValueError(f"executable or controller drift in {path}")
    return {"33": prior, "34": route.FRONT, "off": route.FRONT}


def direct(src, case, seen):
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        proof = Path(tmp)/"proof"
        start = perf_counter()
        with subprocess.Popen([route.FRONT, "--lrat", src, proof], stdout=subprocess.PIPE) as proc:
            try:
                if not select.select([proc.stdout], [], [], 8)[0]:
                    raise TimeoutError("no response from frontend")
                first = proc.stdout.readline()
                ready = perf_counter()-start
                rest = proc.communicate(timeout=8)[0]
            finally:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait()
        elapsed = perf_counter()-start
        marker = first.rstrip() == b"c proof-ready"
        data = dict(seconds=elapsed, ready=ready if marker else None, code=proc.returncode)
        if proc.returncode == 0 and not marker and proof.stat().st_size == 0:
            return data
        if proc.returncode != 20 or not marker or case["result"] != "unsat":
            raise ValueError("unexpected direct result")
        line = next(x for x in rest.decode().splitlines() if x.startswith("c path "))
        fields = line.split()[1:]
        values = dict(zip(fields[::2], fields[1::2], strict=True))
        data.update(path=values["path"], size=proof.stat().st_size)
        data.update({k: int(values[k]) for k in ("layout_us","cover_us","rank_leaves",
                    "rank_roles","join_steps","rank","inputs","columns","proof_steps")})
        route.verify_lrat(src, proof, timeout=120)
        digest = sha(proof)
        data.update(sha256=digest)
        if digest not in seen:
            seen[digest] = replay(src, case, proof)
        return data


def main():
    engines = binaries()
    cases = []
    for name in ("atlas38/inputs","atlas35/inputs1"):
        for case in json.loads((HERE.parent/(name+".json")).read_bytes())["instances"]:
            if case["family"] == "independent-set":
                if get({"gbd": case["gbd"]})["sha256"] != case["sha256"]:
                    raise ValueError("source changed")
                cases.append(case)
    if len(cases) != 9:
        raise ValueError("population changed")
    seen = {}
    out = dict(prior=OLD, front=NEW, checker=CHECKER, controller=CONTROL,
               trials=[], variants=[], replay=seen)
    rng = Random(189)
    for rep in range(3):
        rng.shuffle(cases)
        for case in cases:
            src = cnf(case["gbd"])
            arms = ["33", "34"]
            if case["gbd"][:8] in HARD:
                arms.append("off")
            rng.shuffle(arms)
            for arm in arms:
                r = trial(src, case, arm, engines[arm], seen)
                out["trials"].append(dict(**r, repeat=rep))
        print("repeat", rep, flush=True)
    for case in cases:
        key = case["gbd"][:8]
        if key not in HARD:
            continue
        src = cnf(case["gbd"])
        for seed in (None, 189, 190) if key != "a917b02a" else (None,):
            with tempfile.TemporaryDirectory(dir=WORK) as tmp:
                path = src
                if seed is not None:
                    path = Path(tmp)/"shuffled.cnf"
                    path.write_bytes(encode(case["n"], list(clauses(src,case)), seed))
                row = trial(path, case, "34", route.FRONT, seen)
                actual = direct(path, case, seen)
                print(key, seed, row["status"], actual.get("ready"), flush=True)
                out["variants"].append(dict(gbd=case["gbd"], seed=seed, input_sha256=sha(path),
                                            trial=row, direct=actual))
    with Path("regression.json").open("x") as f:
        print(json.dumps(out, indent=2), file=f)


if __name__ == "__main__":
    main()
