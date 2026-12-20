"""Audit and score the frozen transfer panel without running a solver."""
from collections import Counter
import hashlib
import json
from math import ceil, isfinite
from pathlib import Path
import re
from statistics import median

from .select_cases import HERE, STRATA, retired

ROOT = HERE.parents[2]
ENGINES = ("cadical", "kissat", "ae")
VERSIONS = ("20", "25")
ARMS = tuple(prefix + engine for prefix in ("", "20-", "25-") for engine in ENGINES)
SOLVED = ("SAT", "UNSAT")
MISSES = ("TIMEOUT", "OOM", "CHECK_TIMEOUT", "ERROR", "UNKNOWN")
SHA = re.compile("[0-9a-f]{64}")


def digest(path):
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def read(name):
    return json.loads((HERE / (name+".json")).read_bytes())


def audit_inputs():
    selection, plan, inputs = map(read, ("selection", "freeze", "inputs"))
    for name, target in (("freeze", inputs["plan"]), ("selection", plan["selection"])):
        if digest(HERE/(name+".json")) != target:
            raise ValueError(f"{name} digest mismatch")
    pins = read("../atlas20/panel/freeze")["binaries"]
    pins.update(ae=read("../atlas13/long_freeze")["binaries"]["ae-solver"])
    pins["25"] = read("../atlas25/results")["front"]
    if {k:pins[k] for k in ("20","25","solver","kissat","ae","lrat","drat","decode")} != plan["binaries"]:
        raise ValueError("binary pin changed")
    if tuple(plan["arms"]) != ARMS or any(
        plan[k] != v for k,v in dict(front_ms=1000, transport_ms=3000, seed=0,
                                      bytes=4_000_000_000, seconds=60, check_s=180).items()
    ):
        raise ValueError("protocol changed")
    locks = retired()
    if [p.relative_to(HERE.parent).as_posix() for p in locks] != selection["excluded_locks"]:
        raise ValueError("exclusion list changed")
    seen = {v for p in locks for v in re.findall("[a-f0-9]{32}", p.read_text(encoding="utf-8"))}
    content = {r["sha256"] for p in locks for r in json.loads(p.read_bytes())["instances"]}
    cases = inputs["instances"]
    for row, case in zip(selection["instances"], cases, strict=True):
        if any(case[k] != v for k,v in row.items()):
            raise ValueError("input lock differs from selection")
        for k in ("gbd", "isohash"):
            if case[k] in seen or not re.fullmatch("[a-f0-9]{32}", case[k]):
                raise ValueError("repeated or retired instance")
            seen.add(case[k])
        if not all(SHA.fullmatch(case[k]) for k in ("xz_sha256", "sha256")):
            raise ValueError("missing input digest")
        if case["sha256"] in content:
            raise ValueError("repeated or retired CNF bytes")
        content.add(case["sha256"])
    quotas = Counter((s, f, status) for s, families in STRATA.items()
                     for f, flags in families.items() for status in flags)
    if Counter((c["stratum"], c["family"], c["result"][0]) for c in cases) != quotas:
        raise ValueError("sample quotas changed")
    return cases, plan


def validate(cases, plan, records):
    by = {}
    for trial in records:
        i, arm = trial["index"], trial["arm"]
        if (arm not in ARMS or type(i) is not int or not 0 <= i < len(cases) or (arm,i) in by
                or trial["cpu"] != 32+i or trial["gbd"] != cases[i]["gbd"]):
            raise ValueError("invalid or duplicate trial")
        ver, _, backend = arm.rpartition("-")
        if plan["arms"][arm] != [ver, backend, "binary-drop"]:
            raise ValueError("unexpected backend")
        stages = trial["stages"]
        expected = (["front"] if ver else []) + [backend]
        if [s["engine"] for s in stages] != expected[:len(stages)]:
            raise ValueError("incorrect route")
        if any(not isfinite(s["seconds"]) or s["seconds"] < 0 for s in stages):
            raise ValueError("invalid stage time")
        if len(stages) > 1 and stages[0]["status"] not in ("UNKNOWN", "TIMEOUT"):
            raise ValueError("fallback after a decision")
        status = trial["status"]
        if status in SOLVED:
            if (not stages or stages[-1]["status"] != status or trial["engine"] != stages[-1]["engine"]
                    or status.lower() != cases[i]["result"] or not 0 <= trial["seconds"] <= plan["seconds"]
                    or not 0 <= trial["check_seconds"] < float("inf")):
                raise ValueError("invalid answer or timing")
            proof = "LRAT" if trial["engine"] in ("cadical","front") else "DRAT"
            if trial["certificate"] != ("model" if status == "SAT" else proof):
                raise ValueError("incorrect certificate type")
            if status == "UNSAT" and (trial["trace_bytes"] <= 0 or not SHA.fullmatch(trial["proof_sha256"])
                                     or trial["binary"] != (trial["engine"] != "front")):
                raise ValueError("missing proof metadata")
        elif status not in MISSES:
            raise ValueError("unscored trial")
        by[arm, i] = trial
    if len(by) != len(ARMS)*len(cases):
        raise ValueError("incomplete trial matrix")
    return by


def checked():
    cases, plan = audit_inputs()
    data = read("measurements")
    if data["lock"] != digest(HERE/"inputs.json"):
        raise ValueError("input lock digest mismatch")
    by = validate(cases, plan, data["trials"])
    return cases, plan, by


def won(row):
    return row["status"] in SOLVED


def pairs(by, left, right, ids):
    return Counter((won(by[left,i]), won(by[right,i])) for i in ids)


def head(by, ver, i):
    return [by[f"{ver}-{b}",i]["stages"][0] for b in ENGINES
            if by[f"{ver}-{b}",i]["stages"]]


def overhead(by, ver, i):
    attempts = head(by, ver, i)
    if len(attempts) == 3 and all(s["status"] in ("UNKNOWN","TIMEOUT") for s in attempts):
        return median(s["seconds"] for s in attempts)*1000
    return None


def summary(nums):
    a = sorted(nums)
    return [median(a), a[ceil(.95*len(a))-1], a[-1]] if a else []


def fmt(x):
    return "–" if x is None else f"{x:.2f}"


def brief(t):
    if not won(t):
        return {"TIMEOUT":"TO", "CHECK_TIMEOUT":"CT"}.get(t["status"], t["status"])
    return ("**" if t["engine"]=="front" else "") + f"{t['seconds']:.3f}" + (
        "**" if t["engine"]=="front" else "")


def route(by, ver, i):
    labels = set()
    for s in head(by, ver, i):
        labels.add(s["stats"].get("path", s["status"]).replace("TIMEOUT","cap"))
    return ", ".join(sorted(labels)) or "–"

def score(cases, plan, by):
    ids = list(range(len(cases)))
    strata = {name:[i for i in ids if cases[i]["stratum"] == name] for name in STRATA}
    lines = ["# Atlas 2.5 release comparison", "",
             "All 32 cases use seed zero. A solve requires a checked model or replayed proof.",
             "PAR-2 sums solver wall time including screening, charging 120 s per unverified answer.",
             "Check time includes only completed successful checks. Peak is the largest trial cgroup charge in decimal GB.",
             "", "| Arm | SAT | UNSAT | Total | Transfer /16 | Controls /16 | PAR-2 s | Check s | Peak GB | TO | OOM | CT | Other |",
             "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for arm in ARMS:
        rows = [by[arm,i] for i in ids]
        counts = Counter(t["status"] for t in rows)
        cost = sum(t["seconds"] if won(t) else plan["seconds"]*2 for t in rows)
        check = sum(t["check_seconds"] for t in rows if won(t))
        peak = max(t["peak"] for t in rows)/1e9
        a, b = [sum(won(by[arm,i]) for i in subset) for subset in strata.values()]
        lines.append(f"| {arm} | {counts['SAT']} | {counts['UNSAT']} | {a+b} | {a} | {b} | "
                     f"{cost:.2f} | {check:.2f} | {peak:.3f} | {counts['TIMEOUT']} | "
                     f"{counts['OOM']} | {counts['CHECK_TIMEOUT']} | {counts['ERROR']+counts['UNKNOWN']} |")
    lines += ["", "## Paired outcomes", "",
              "Each row compares the same backend on the same input IDs. A win or loss changes verified status.",
              "", "| Left | Right | Both | Left only | Right only | Neither | Added IDs | Lost IDs |",
              "|---|---|---:|---:|---:|---:|---|---|"]
    for b in ENGINES:
        left = "25-"+b
        for right in ("20-"+b, b):
            c = pairs(by, left, right, ids)
            def only(a, z):
                return ", ".join(cases[i]["gbd"][:8] for i in ids if won(by[a,i]) and not won(by[z,i])) or "–"
            lines.append(f"| {left} | {right} | {c[True,True]} | {c[True,False]} | {c[False,True]} | "
                         f"{c[False,False]} | {only(left,right)} | {only(right,left)} |")
    lines += ["", "## Frontend cost on misses", "",
              "For each release take the median frontend wall time across its three runs on an input.",
              "Include an input only if all three screens returned unknown or reached their deadline on both releases.",
              "Costs include process launch and input reads. P95 uses nearest rank. Caps count individual screens.",
              "", "| Cases | Inputs | Version | Median ms | P95 ms | Max ms | Caps |",
              "|---|---:|---|---:|---:|---:|---:|"]
    for group, subset in {"all":ids, **strata}.items():
        shared = [i for i in subset if all(overhead(by,v,i) is not None for v in VERSIONS)]
        for ver in VERSIONS:
            stats = summary(overhead(by,ver,i) for i in shared)
            caps = sum(s["status"] == "TIMEOUT" for i in shared for s in head(by,ver,i))
            centers = " | ".join(map(fmt, stats)) if stats else "– | – | –"
            lines.append(f"| {group} | {len(shared)} | {ver} | {centers} | {caps} |")
    lines += ["", "## Per-input results", "",
              "Times are seconds. Bold means a verified frontend answer. TO denotes solver timeout, CT denotes checker timeout, "
              "and OOM denotes a memory kill anywhere in the trial. A cap applies to the frontend alone.", ""]
    for group, subset in strata.items():
        lines += ["### "+group.capitalize(), "",
                  "| Family | GBD | Status | "+" | ".join(ARMS)+" |",
                  "|---|---|---|"+"---:|"*len(ARMS)]
        for i in subset:
            c = cases[i]
            cells = " | ".join(brief(by[arm,i]) for arm in ARMS)
            lines.append(f"| {c['family']} | {c['gbd'][:8]} | {c['result']} | {cells} |")
        lines.append("")
    lines += ["## Structural attribution", "",
              "Routes are the distinct frontend paths observed. An empty timing cell means fewer than three misses. "
              "The delta uses matching inputs and is positive when 2.5 took longer.",
              "", "| Family | GBD | 2.0 path | 2.5 path | 2.0 miss ms | 2.5 miss ms | Delta ms |",
              "|---|---|---|---|---:|---:|---:|"]
    for i in sorted(ids, key=lambda x:cases[x]["family"]):
        c = cases[i]
        a,b = (overhead(by,v,i) for v in VERSIONS)
        diff = None if a is None or b is None else b-a
        lines.append(f"| {c['family']} | {c['gbd'][:8]} | {route(by,'20',i)} | {route(by,'25',i)} | "
                     f"{fmt(a)} | {fmt(b)} | {fmt(diff)} |")
    return "\n".join(lines)+"\n"


if __name__ == "__main__":
    print(score(*checked()), end="")
