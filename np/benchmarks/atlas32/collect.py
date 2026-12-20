"""Verify every solution, including the lift through the saved CaDiCaL extension."""
from hashlib import sha256
import json
import lzma
from pathlib import Path
from time import perf_counter

from .experiment import (OUT, BASEBALL, CADICAL, bind, cases, sha, source,
                         statistics, verified)


def model(path, n):
    # --modelalllits produces a complete vector, one literal per variable.
    values = bytearray(n + 1)
    status = ended = False
    count = 0
    with path.open("rb") as f:
        for line in f:
            if line.split() == [b"s", b"SATISFIABLE"] and not status:
                status = True
                continue
            if not status or not line.startswith(b"v ") or ended:
                raise ValueError("unexpected solution line")
            for lit in map(int, line.split()[1:]):
                if ended or abs(lit) > n:
                    raise ValueError("invalid literal")
                if not lit:
                    ended = True
                else:
                    count += 1
                    if abs(lit) != count:
                        raise ValueError("incomplete or unordered assignment")
                    values[count] = lit > 0
    if not ended or count != n:
        raise ValueError("missing assignment")
    return values


def satisfied(row, values):
    return any(values[abs(x)] == (x > 0) for x in row)


def check(src, values):
    with src.open("rb") as f:
        p, cnf, n, m = f.readline().split()
        if (p, cnf) != (b"p", b"cnf") or int(n) + 1 != len(values):
            raise ValueError("bad model dimension")
        count = 0
        for line in f:
            *row, end = map(int, line.split())
            count += 1
            if end or 0 in row or not satisfied(row, values):
                raise ValueError((src.name, count, "unsatisfied or malformed"))
        if count != int(m):
            raise ValueError("clause count mismatch")


def extend(path, values):
    # write_extension traverses witnesses backwards already. Do not reverse again.
    with path.open("rb") as f:
        for line in f:
            row = list(map(int, line.split()))
            if row.count(0) != 2 or row[-1]:
                raise ValueError("bad extension")
            cut = row.index(0)
            if not satisfied(row[:cut], values):
                for x in row[cut+1:-1]:
                    values[abs(x)] = x > 0
                if not satisfied(row[:cut], values):
                    raise ValueError("bad witness")


def certify(t, r, original):
    start = perf_counter()
    k, arm = t["case"], t["arm"]
    path = OUT / (t["id"] + ".sol")
    raw = verified(original)
    values = model(path, original["n"])
    src = source(k, arm)
    check(src, values)
    if k != BASEBALL and arm != "raw":
        extend(OUT / (k + ".ext"), values)
    if raw != src:
        check(raw, values)
    digest = sha256(values).hexdigest()
    (OUT / (digest + ".xz")).write_bytes(lzma.compress(values))
    r.update(assignment=digest, witness_sha256=sha(path), check_s=perf_counter()-start)


def collect():
    manifest = OUT / "manifest.json"
    plan = json.loads(manifest.read_bytes())
    if sha(CADICAL) != plan["cadical"] or sha(Path(__file__).with_name("experiment.py")) != plan["runner"]:
        raise ValueError("build changed")
    originals = {r["gbd"][:8]: r for r in cases()}
    for k, item in plan["inputs"].items():
        bind(k, source(k, "base"))
        if item["extension"] and item["extension"] != sha(OUT / (k + ".ext")):
            raise ValueError("extension changed")
        for arm, info in item["arms"].items():
            if sha(source(k, arm)) != info["input"]:
                raise ValueError("input drift")
    records = []
    for t in plan["plan"]:
        base = OUT / t["id"]
        r = json.loads(base.with_suffix(".json").read_bytes())
        log = base.with_suffix(".log")
        text = log.read_text()
        if r["id"] != t["id"] or sha(log) != r["log_sha256"]:
            raise ValueError("log mismatch")
        if any(r[k] != v for k, v in statistics(text).items()):
            raise ValueError("statistics mismatch")
        if r["exit"] == 10:
            certify(t, r, originals[t["case"]])
        elif r["exit"] != 0 or base.with_suffix(".sol").read_bytes().strip() != b"c UNKNOWN":
            raise ValueError("unscorable exit")
        records.append(r)
    (OUT / "records.json").write_text(json.dumps(
        dict(manifest=sha(manifest), records=records), indent=1) + "\n")


if __name__ == "__main__":
    collect()
