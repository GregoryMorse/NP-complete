"""Verify the frozen archives and score only the two predeclared strata."""
from collections import Counter
from hashlib import sha256
import json
from math import isfinite
import re

from np.benchmarks.atlas26.report import (ENGINES, MISSES, SHA, brief, pairs,
                                          summary, won)
from .select_cases import BROAD, CONTROL, FOCUS, HERE, RELEASE, locks, rank

ARMS = (*ENGINES, "25-cadical", "27-cadical", "27-kissat", "27-ae")
FREEZE = "28296b625c4a6610a6b9e5f88db76815f3f53829c6dbd1f93c5cb0020376806c"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read(name):
    return json.loads((HERE / (name+".json")).read_bytes())


def require(test, reason):
    if not test:
        raise ValueError(reason)


def audit_inputs():
    plan, selected = read("freeze"), read("selection")
    require(digest(HERE/"freeze.json") == FREEZE and plan["release"] == RELEASE
            and plan["control"] == CONTROL and tuple(plan["arms"]) == ARMS, "freeze changed")
    for key, name in (("selection","selection"), ("prior_hashes","retired")):
        require(digest(HERE/f"{name}.json") == plan[key], "draw changed")
    pins = read("../atlas26/freeze")["binaries"]
    del pins["20"]
    pins["27"] = read("../atlas28/puzzle")["front"]
    require(plan["binaries"] == pins, "executable pins changed")
    prior = locks()
    require(selected["excluded_locks"] == [p.relative_to(HERE.parent).as_posix() for p in prior],
            "earlier locks changed")
    excluded = {h for p in prior for h in re.findall("[0-9a-f]{32}",p.read_text(encoding="utf-8"))}
    raw = set(read("retired"))
    require(raw == {r["sha256"] for p in prior for r in json.loads(p.read_bytes())["instances"]},
            "retired content changed")
    ids, compressed, scored, cases = set(), set(), set(), []
    for shard, indices in enumerate(plan["shards"]):
        lock = read(f"inputs{shard}")
        require(lock["plan"] == FREEZE and lock["shard"] == shard, "input receipt mismatch")
        for i, c in zip(indices, lock["instances"], strict=True):
            require(i == len(cases) and all(c[k] == v for k,v in selected["instances"][i].items()),
                    "case differs from selection")
            g, h = c["gbd"], c["isohash"]
            require(all(re.fullmatch("[0-9a-f]{32}", x) and x not in excluded for x in (g,h))
                    and g not in ids, "retired or duplicate ID")
            ids.add(g)
            if c["stratum"] != "diagnostic":
                require(h not in scored and c["result"] in ("sat","unsat"), "invalid scoring set")
                scored.add(h)
            require(c["family"] in (FOCUS if shard else BROAD), "family outside draw")
            require(SHA.fullmatch(c["sha256"]) and SHA.fullmatch(c["xz_sha256"])
                    and c["sha256"] not in raw and c["xz_sha256"] not in compressed,
                    "invalid or repeated formula digest")
            raw.add(c["sha256"])
            compressed.add(c["xz_sha256"])
            cases.append(c)
    require([c["stratum"] for c in cases] == ["broad"]*32 + ["focus"]*15 + ["diagnostic"]*4,
            "sample sizes changed")
    for group in ("broad", "focus", "diagnostic"):
        rows = [c for c in cases if c["stratum"] == group]
        require(rows == sorted(rows,key=rank), "draw order changed")
    return cases, plan


def validate(cases, plan, records):
    by, observed = {}, {}
    for trial in records:
        i, arm = trial["index"], trial["arm"]
        require(type(i) is int and 0 <= i < len(cases) and arm in ARMS and (arm,i) not in by
                and trial["cpu"] == 32+i%32 and trial["gbd"] == cases[i]["gbd"]
                and trial["peak"] > 0, "invalid or duplicate trial")
        ver, _, backend = arm.rpartition("-")
        stages = trial["stages"]
        expected = (["front"] if ver else []) + [backend]
        require(plan["arms"][arm] == [ver,backend,"binary-drop"]
                and [s["engine"] for s in stages] == expected[:len(stages)], "incorrect route")
        for stage in stages:
            require(isfinite(stage["seconds"]) and stage["seconds"] >= 0, "bad stage timing")
        require(all(s["status"] in ("UNKNOWN","TIMEOUT") for s in stages[:-1]),
                "fallback after decision")
        status = trial["status"]
        if won(trial):
            require(stages and stages[-1]["status"] == status and trial["engine"] == stages[-1]["engine"]
                    and 0 <= sum(s["seconds"] for s in stages) <= trial["seconds"] <= plan["seconds"]
                    and 0 <= trial["check_seconds"] < float("inf"), "answer or timing mismatch")
            require(cases[i]["result"] in ("unknown",status.lower())
                    and observed.setdefault(i,status) == status, "contradictory answers")
            for s in stages:
                require(s["proof_mode"] == ("text" if s["engine"]=="front" else "binary-drop"),
                        "unexpected proof policy")
            cert = "LRAT" if trial["engine"] in ("front","cadical") else "DRAT"
            require(trial["certificate"] == ("model" if status=="SAT" else cert),
                    "wrong certificate")
            if status == "UNSAT":
                require(trial["trace_bytes"] > 0 and SHA.fullmatch(trial["proof_sha256"])
                        and trial["binary"] == (trial["engine"] != "front"), "invalid proof metadata")
        else:
            require(status in MISSES, "unsupported trial status")
        by[arm,i] = trial
    require(len(by) == len(cases)*len(ARMS), "incomplete trial matrix")
    return by


def checked():
    cases, plan = audit_inputs()
    records = []
    for shard, indices in enumerate(plan["shards"]):
        data = read(f"measurements{shard}")
        require(data["shard"] == shard and data["lock"] == digest(HERE/f"inputs{shard}.json")
                and data["elapsed"] > 0, "wrong measurement receipt")
        order = [(i,arm) for i in indices for arm in sorted(ARMS, key=lambda a:
                 sha256((cases[i]["gbd"]+"/"+a).encode()).digest())]
        require(order == [(r["index"],r["arm"]) for r in data["trials"]], "trial order changed")
        records.extend(data["trials"])
    return cases, plan, validate(cases, plan, records)


def path(row):
    if not row["stages"]:
        return "no stage"
    s = row["stages"][0]
    return s["stats"].get("path", s["status"]).replace("TIMEOUT","cap")


def score(cases, plan, by):
    lines = ["# Frozen Atlas 2.7 evaluation", "",
             "One seed. PAR-2 charges 120 s for each unverified answer and includes screening time.",
             "Check seconds sum completed successful checks only. Peak is the maximum trial cgroup charge in decimal GB.",
             "TO means solve timeout, CT checker timeout and OOM a memory kill anywhere in the trial.",
             "Per-input cells give seconds. **Bold** indicates a checked frontend answer.",
             "The status column gives the archived label. The final four cases are excluded from all scores.", ""]
    for group in ("broad","focus","diagnostic"):
        ids = [i for i,c in enumerate(cases) if c["stratum"] == group]
        lines += [f"## {group.capitalize()} ({len(ids)})", ""]
        if group != "diagnostic":
            lines += ["| Arm | SAT | UNSAT | Solved | PAR-2 s | Check s | Peak GB | TO | CT | OOM | Other |",
                      "|---|"+"---:|"*10]
            for arm in ARMS:
                rows = [by[arm,i] for i in ids]
                n = Counter(t["status"] for t in rows)
                cost = sum(t["seconds"] if won(t) else plan["seconds"]*2 for t in rows)
                check = sum(t["check_seconds"] for t in rows if won(t))
                peak = max(t["peak"] for t in rows)/1e9
                lines.append(f"| {arm} | {n['SAT']} | {n['UNSAT']} | {sum(map(won,rows))} | "
                             f"{cost:.2f} | {check:.2f} | {peak:.3f} | {n['TIMEOUT']} | "
                             f"{n['CHECK_TIMEOUT']} | {n['OOM']} | {n['ERROR']+n['UNKNOWN']} |")
            lines += ["", "| Left | Right | Both | Left only | Right only | Neither | Added IDs | Lost IDs |",
                      "|---|---|---:|---:|---:|---:|---|---|"]
            for right in ("25-cadical", *ENGINES):
                left = "27-"+right.split("-")[-1]
                c = pairs(by,left,right,ids)
                def only(a,b):
                    return ", ".join(cases[i]["gbd"][:8] for i in ids
                                     if won(by[a,i]) and not won(by[b,i])) or "-"
                lines.append(f"| {left} | {right} | {c[True,True]} | {c[True,False]} | {c[False,True]} | "
                             f"{c[False,False]} | {only(left,right)} | {only(right,left)} |")
            lines += ["", "Shared frontend misses on the paired CaDiCaL runs include capped screens.",
                      "Times include launch and input reads. P95 uses nearest rank.", "",
                      "| Version | Cases | Median ms | P95 ms | Max ms | Caps |", "|---|---:|---:|---:|---:|---:|"]
            shared = [i for i in ids if all(by[v,i]["stages"] and
                      by[v,i]["stages"][0]["status"] in ("UNKNOWN","TIMEOUT")
                      for v in ("25-cadical","27-cadical"))]
            for arm in ("25-cadical","27-cadical"):
                stages = [by[arm,i]["stages"][0] for i in shared]
                stats = summary(s["seconds"]*1000 for s in stages)
                values = " | ".join(f"{x:.2f}" for x in stats) if stats else "- | - | -"
                lines.append(f"| {arm} | {len(shared)} | {values} | {sum(s['status']=='TIMEOUT' for s in stages)} |")
            lines += [""]
        lines += ["| Family | GBD | Status | "+" | ".join(ARMS)+" | 2.5 screen | 2.7 screens |",
                  "|---|---|---|"+"---:|"*len(ARMS)+"---|---|"]
        for i in ids:
            c = cases[i]
            cells = " | ".join(brief(by[arm,i]) for arm in ARMS)
            routes = ", ".join(sorted({path(by["27-"+b,i]) for b in ENGINES}))
            lines.append(f"| {c['family']} | {c['gbd'][:8]} | {c['result']} | {cells} | "
                         f"{path(by['25-cadical',i])} | {routes} |")
        lines.append("")
    return "\n".join(lines)


if __name__ == "__main__":
    print(score(*checked()), end="")
