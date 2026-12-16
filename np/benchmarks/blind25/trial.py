"""Run one solver and its checker in a fresh bounded process tree."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from time import perf_counter

from np.competitive_sat import verify_drat
from np.native_sat.bench import checker, executable, verify_lrat, verify_model
from np.native_sat.build import sha
from np.optimality.memory import limit_memory, peak_memory
from .build import binary
from .data import WORK, cnf

ENGINES = ("cadical", "plain", "atlas", "kissat", "ae")
FLAGS = {
    "cadical": ["-q", "--no-binary", "--modelalllits", "--lrat"],
    "plain": ["--plain", "--lrat"],
    "atlas": ["--lrat"],
    "kissat": ["--no-binary"],
    "ae": ["--no-binary"],
}
TIMEOUT = 30
CHECK_TIMEOUT = 300
BUDGET = 1800


def program(engine):
    return binary(engine) if engine in ("kissat", "ae") else executable(engine)


def tools():
    return {f.name: sha(f) for f in [*(program(e) for e in ENGINES), checker(False), checker(True)]}


def solve(engine, src, seed, tmp, deadline=TIMEOUT):
    lrat = "--lrat" in FLAGS[engine]
    proof = tmp/("proof.lrat" if lrat else "proof.drat")
    stdout, stderr = tmp/"answer", tmp/"stderr"
    cmd = [program(engine), *FLAGS[engine], f"--seed={seed}", src, proof]
    code = None
    with stdout.open("xb") as out, stderr.open("xb") as err:
        start = perf_counter()
        try:
            code = subprocess.run(cmd, stdout=out, stderr=err, timeout=deadline).returncode
        except subprocess.TimeoutExpired:
            pass
        elapsed = perf_counter()-start
    # In particular, keep the full peak even for killed processes.
    row = dict(status="TIMEOUT", seconds=round(elapsed, 6), par2=2*deadline,
               solve_peak_bytes=peak_memory(), exit_code=code,
               output_bytes=stdout.stat().st_size, trace_bytes=proof.stat().st_size if proof.is_file() else 0)
    if code is None or elapsed > deadline:
        return row

    statuses = []
    witness = False
    with stdout.open("rb") as f:
        for line in f:
            if line.startswith(b"s "):
                statuses.append(line.strip())
            if line.startswith(b"v "):
                witness = True
            if line.startswith(b"c path "):
                fields = line.decode("ascii").split()[1:]
                row["stats"] = {k: v if k == "path" else int(v)
                                for k,v in zip(fields[::2],fields[1::2],strict=True)}
    want = {10:b"s SATISFIABLE", 20:b"s UNSATISFIABLE", 0:b"s UNKNOWN"}.get(code)
    if not want or statuses != [want] or (witness and code != 10):
        with stderr.open("rb") as f:
            message = f.read(300).decode("ascii", errors="replace")
        row.update(status="ERROR", detail=message or repr(statuses[:2]))
        return row
    if not code:
        row.update(status="UNKNOWN")
        return row
    row["claimed"] = "sat" if code == 10 else "unsat"
    row["certificate"] = "model" if code == 10 else ("LRAT" if lrat else "DRAT")
    row["answer_sha256"] = sha(stdout)
    if code == 20 and proof.is_file():
        row["proof_sha256"] = sha(proof)
    start = perf_counter()
    try:
        if code == 10:
            with stdout.open("r", encoding="ascii") as f:
                verify_model(src.read_bytes(), (s.rstrip() for s in f))
        else:
            if not row["trace_bytes"]:
                raise ValueError("absent or empty certificate")
            if lrat:
                verify_lrat(src, proof, timeout=CHECK_TIMEOUT)
            else:
                verify_drat(checker(False), src, proof, timeout=CHECK_TIMEOUT)
    except subprocess.TimeoutExpired:
        row.update(status="CHECK_TIMEOUT")
    except (OSError, RuntimeError, ValueError, MemoryError) as err:
        row.update(status="UNVERIFIED", detail=str(err)[-600:])
    else:
        row.update(status=row["claimed"].upper(), par2=row["seconds"])
    row.update(check_seconds=round(perf_counter()-start,6))
    return row


def main():
    memory = limit_memory(BUDGET)
    engine, gbd, seed, src_digest, exe_digest = sys.argv[1:]
    src = cnf(gbd)
    if sha(src) != src_digest or sha(program(engine)) != exe_digest:
        raise ValueError("the locked input or binary changed")
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        result = solve(engine, src, int(seed), Path(tmp))
        result.update(peak_bytes=peak_memory(), limit=memory["hard_bytes"])
        if result["status"] in ("UNVERIFIED","ERROR","CHECK_TIMEOUT"):
            # Preserve the diagnostic trace for independent replay.
            save = WORK/"rejected"/f"{gbd}-{seed}-{engine}"
            save.mkdir(parents=True,exist_ok=True)
            for path in Path(tmp).iterdir():
                if path.stat().st_size:
                    path.replace(save/path.name)
    print(json.dumps(result))


if __name__ == "__main__":
    main()
