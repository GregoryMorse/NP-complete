"""Run or resume exactly the frozen 40 x 3 x 5 plan, one engine at a time."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import shutil
import subprocess
import sys
import time

from np.native_sat.build import HERE as NATIVE, sha
from .data import HERE, LOCK, WORK, SELECTION_HASH, locked, selection
from .trial import BUDGET, CHECK_TIMEOUT, ENGINES, FLAGS, TIMEOUT, program, tools

REVISION = "2efba2d3e461c42bc903ab22c94e60e9e63979df"
ORDER_SEED = int(SELECTION_HASH[:16],16)
SOURCES = ("build.py","trial.py","data.py","run.py")
DEFAULT = WORK/"evaluation"


def now():
    return datetime.now(timezone.utc).isoformat()


def schedule():
    panel = selection()
    contract = panel["protocol"]
    if (contract["timeout_seconds"] != TIMEOUT or contract["memory_limit_bytes"] != BUDGET*1_000_000
            or contract["seeds"] != [0,1,2]):
        raise ValueError("protocol mismatch")
    rng = random.Random(ORDER_SEED)
    todo = []
    for seed in contract["seeds"]:
        instances = list(panel["instances"])
        rng.shuffle(instances)
        for instance in instances:
            engines = list(ENGINES)
            rng.shuffle(engines)
            for engine in engines:
                todo.append((instance["gbd"], seed, engine))
    return todo


def digest(value):
    return hashlib.sha256(json.dumps(value,separators=(",",":")).encode("ascii")).hexdigest()


def metadata(plan):
    frozen = json.loads((NATIVE.parent/"results"/"atlas-sat-v02-main2025.json").read_bytes())
    for name, h in frozen["sources"].items():
        if sha(NATIVE/name) != h:
            raise ValueError(f"source differs from Atlas 0.2: {name}")
    binaries = tools()
    builds = json.loads((WORK/"build.json").read_bytes())
    for engine in ("kissat","ae"):
        name = program(engine).name
        if builds["engines"][engine]["sha256"] != binaries[name]:
            raise ValueError("unrecognized external executable")
    return dict(revision=REVISION, original_hashes=frozen["sha256"],
                same_as_original=all(binaries.get(k)==v for k,v in frozen["sha256"].items()),
                cadical=frozen["cadical"], checker=frozen["checker"], external=builds,
                binary_sha256=binaries, sources={name:sha(HERE/name) for name in SOURCES},
                protocol=selection()["protocol"], engines=ENGINES, flags=FLAGS,
                checker_timeout=CHECK_TIMEOUT, input_lock_sha256=sha(LOCK),
                selection_sha256=SELECTION_HASH, schedule_sha256=digest(plan),
                order_seed=ORDER_SEED, python=platform.python_version(), host=platform.platform(),
                cpu=platform.processor(), cpu_count=os.cpu_count())


def atomic_write(path, data):
    tmp = path.with_suffix(".pending")
    with tmp.open("w", encoding="utf-8",newline="\n") as f:
        json.dump(data,f,indent=2)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    tmp.replace(path)


def checkpoint(directory, signature):
    meta = directory/"environment.json"
    if meta.exists():
        before = json.loads(meta.read_bytes())
        if before["configuration"] != signature:
            raise ValueError("resume requires the original environment")
    else:
        atomic_write(meta, dict(started=now(),configuration=signature))


def run(directory):
    if os.name != "nt":
        raise RuntimeError("this protocol uses Windows Job Object memory accounting")
    import msvcrt
    directory.mkdir(exist_ok=True,parents=True)
    guard = (WORK/"active.lock").open("a+b")
    guard.seek(0)
    msvcrt.locking(guard.fileno(),msvcrt.LK_NBLCK,1)
    plan = schedule()
    inputs = {r["gbd"]:r for r in locked()}
    labels = {r["gbd"]:r for r in selection()["instances"]}
    signature = metadata(plan)
    # Normalize tuples to JSON arrays before comparing a resumed run.
    checkpoint(directory,json.loads(json.dumps(signature)))
    print("schedule",signature["schedule_sha256"],"trials",len(plan),flush=True)
    for i, (gbd,seed,engine) in enumerate(plan,1):
        output = directory/f"{i:04d}.json"
        if output.exists():
            old = json.loads(output.read_bytes())
            if (old["gbd"],old["seed"],old["engine"]) != (gbd,seed,engine):
                raise ValueError("inconsistent checkpoint")
            continue
        if shutil.disk_usage(WORK).free < 3_000_000_000:
            raise OSError("insufficient free disk for proofs")
        if tools() != signature["binary_sha256"] or any(
                sha(HERE/n)!=h for n,h in signature["sources"].items()):
            raise ValueError("evaluation artifacts changed")
        start = now()
        cmd = [sys.executable,"-X","utf8","-B","-m","np.benchmarks.blind25.trial",engine,
               gbd,str(seed),inputs[gbd]["sha256"],signature["binary_sha256"][program(engine).name]]
        result = subprocess.run(cmd,capture_output=True,check=False)
        if result.returncode:
            raise RuntimeError(f"trial worker {i} failed: {result.stderr[-1000:]!r}")
        row = json.loads(result.stdout)
        if row.get("limit") != BUDGET*1_000_000:
            raise ValueError("worker limit mismatch")
        if row["status"] in ("SAT","UNSAT") and row["status"].lower() != labels[gbd]["result"]:
            raise ValueError(f"checked answer disagrees with public label on {gbd}")
        row.update(index=i,gbd=gbd,engine=engine,seed=seed,started=start,finished=now())
        atomic_write(output,row)
        print(i,gbd,seed,engine,row["status"],row["seconds"],row["peak_bytes"],flush=True)
    atomic_write(directory/"complete.json",dict(count=len(plan),finished=now()))
    guard.close()


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--directory", type=Path, default=DEFAULT)
    run(cli.parse_args().directory)
