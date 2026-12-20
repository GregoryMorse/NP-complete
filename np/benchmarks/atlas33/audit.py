"""Verify the frozen sample and all trial, window and replay receipts offline."""
from collections import Counter
from hashlib import sha256
import json
from math import isfinite
import re

from np.benchmarks.atlas26.report import ENGINES, MISSES, SHA, won
from .select_cases import BROAD, DIGESTS, FOCUS, HERE, SOURCE, prior, rank, retired

ARMS = tuple(prefix+b for prefix in ("", "27-", "30-") for b in ENGINES)
OFF = "30-off"
ALL = ARMS + (OFF,)
FREEZE = "9dfdc1ca594a168df77a1ef4bf250a778dbf33d6ee11fa84be8edc218ee7e4ba"
CONTROL = "3bf1550ac416a5b2e8662cb0657edd77b671feb4"
RELEASE = "20252994f61678f5c6348e830b6d497e47d0b93f"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read(name):
    return json.loads((HERE/(name+".json")).read_bytes())


def require(test, reason):
    if not test:
        raise ValueError(reason)


def audit_inputs():
    plan, selected = read("freeze"), read("selection")
    require(digest(HERE/"freeze.json") == FREEZE and plan["release"] == RELEASE
            and plan["control"] == CONTROL and tuple(plan["arms"]) == ARMS, "freeze changed")
    for key, name in (("selection", "selection"), ("prior_hashes", "retired")):
        require(digest(HERE/f"{name}.json") == plan[key], "draw changed")
    for name in ("run.py", "select_cases.py"):
        require(digest(HERE/name) == plan["sources"]["np/benchmarks/atlas33/"+name],
                "study code changed")
    pins = read("../atlas29/freeze")["binaries"]
    del pins["25"]
    pins["30"] = read("../atlas31/windows")["front"]
    require(plan["binaries"] == pins, "executable pins changed")
    require(selected["sources"] == {SOURCE+str(y): h for y, h in DIGESTS.items()},
            "metadata drift")
    locks = prior()
    require(selected["excluded_locks"] == [p.relative_to(HERE.parent).as_posix() for p in locks],
            "earlier locks changed")
    excluded = {h for p in locks for h in re.findall("[0-9a-f]{32}", p.read_text(encoding="utf-8"))}
    raw = set(read("retired"))
    require(sorted(raw) == retired() and len(raw) == 522 and
            raw == {r["sha256"] for p in locks for r in json.loads(p.read_bytes())["instances"]},
            "retired content changed")
    compressed, cases = set(), []
    for shard, indices in enumerate(plan["shards"]):
        lock = read(f"inputs{shard}")
        require(lock["plan"] == FREEZE and lock["shard"] == shard, "input receipt mismatch")
        for i, c in zip(indices, lock["instances"], strict=True):
            require(i == len(cases) and all(c[k] == v for k, v in selected["instances"][i].items()),
                    "case differs from selection")
            g, h = c["gbd"], c["isohash"]
            require(all(re.fullmatch("[0-9a-f]{32}", x) and x not in excluded for x in (g, h)),
                    "reused identifier or isohash")
            excluded.update((g, h))
            require(c["result"] in ("sat", "unsat") and c["family"] in (FOCUS if shard else BROAD),
                    "case outside draw")
            require(SHA.fullmatch(c["sha256"]) and SHA.fullmatch(c["xz_sha256"])
                    and c["sha256"] not in raw and c["xz_sha256"] not in compressed,
                    "invalid or repeated formula digest")
            raw.add(c["sha256"])
            compressed.add(c["xz_sha256"])
            cases.append(c)
    require([c["stratum"] for c in cases] == ["broad"]*32 + ["focus"]*22, "sample size changed")
    for rows in (cases[:32], cases[32:]):
        require(rows == sorted(rows, key=rank), "draw order changed")
    focus = Counter((c["family"], c["result"]) for c in cases[32:])
    for family, quotas in FOCUS.items():
        require(tuple(focus[family, status] for status in ("sat", "unsat")) == quotas, "quota drift")
    return cases, plan


def front(t):
    return t["stages"][0] if t["stages"] and t["stages"][0]["engine"] == "front" else None


def hit(t):
    return won(t) and t["engine"] == "front"


def extension(t):
    stage = front(t)
    keys = [k for k in stage["stats"] if k.endswith("_extension")] if stage else []
    if not keys:
        return None
    require(len(keys) == 1 and stage["stats"][keys[0]] == 1, "invalid deadline markers")
    name = keys[0].removesuffix("_extension")
    require(name == "planning" or
            (name in ("binary", "support") and t["arm"].startswith("30-") and t["arm"] != OFF),
            "extension on wrong configuration")
    return name


def validate(cases, plan, records):
    by = {}
    for trial in records:
        i, arm = trial["index"], trial["arm"]
        require(type(i) is int and 0 <= i < len(cases) and arm in ALL and (arm, i) not in by
                and trial["cpu"] == 32+i%32 and trial["gbd"] == cases[i]["gbd"]
                and trial["peak"] > 0, "invalid or duplicate trial")
        ver, _, backend = arm.rpartition("-")
        stages = trial["stages"]
        expected = (["front"] if ver else []) + ([backend] if arm != OFF else [])
        require((arm == OFF or plan["arms"][arm] == [ver, backend, "binary-drop"])
                and [s["engine"] for s in stages] == expected[:len(stages)], "incorrect route")
        for stage in stages:
            require(isfinite(stage["seconds"]) and stage["seconds"] >= 0, "bad stage timing")
        require(all(s["status"] in ("UNKNOWN", "TIMEOUT") for s in stages[:-1]),
                "fallback after decision")
        extension(trial)
        status = trial["status"]
        if won(trial):
            require(stages and stages[-1]["status"] == status and trial["engine"] == stages[-1]["engine"]
                    and 0 <= sum(s["seconds"] for s in stages) <= trial["seconds"] <= plan["seconds"]
                    and 0 <= trial["check_seconds"] < float("inf"), "answer or timing mismatch")
            require(cases[i]["result"] == status.lower(), "contradictory answers")
            for s in stages:
                require(s["proof_mode"] == ("text" if s["engine"] == "front" else "binary-drop"),
                        "unexpected proof policy")
            cert = "LRAT" if trial["engine"] in ("front", "cadical") else "DRAT"
            require(trial["certificate"] == ("model" if status == "SAT" else cert),
                    "wrong certificate")
            if status == "UNSAT":
                require(trial["trace_bytes"] > 0 and SHA.fullmatch(trial["proof_sha256"])
                        and trial["binary"] == (trial["engine"] != "front"), "invalid proof metadata")
        else:
            require(status in MISSES, "unsupported trial status")
        by[arm, i] = trial
    require(len(by) == len(cases)*len(ALL), "incomplete trial matrix")
    return by


def checked():
    cases, plan = audit_inputs()
    records = []
    for shard, indices in enumerate(plan["shards"]):
        data = read(f"measurements{shard}")
        require(data["shard"] == shard and data["lock"] == digest(HERE/f"inputs{shard}.json")
                and data["elapsed"] > 0, "wrong measurement receipt")
        order = [(i, arm) for i in indices for arm in sorted(ALL, key=lambda a:
                 sha256((cases[i]["gbd"]+"/"+a).encode()).digest())]
        require(order == [(r["index"], r["arm"]) for r in data["trials"]], "trial order changed")
        records.extend(data["trials"])
    return cases, plan, validate(cases, plan, records)


def audit_replay(cases, plan, by):
    for shard, indices in enumerate(plan["shards"]):
        replay = read(f"replay{shard}")
        require(replay["measurements"] == digest(HERE/f"measurements{shard}.json"), "replay receipt")
        expected = [i for i in indices if any(hit(by[a, i]) for a in ALL)]
        for i, row in zip(expected, replay["records"], strict=True):
            require(row["index"] == i and row["gbd"] == cases[i]["gbd"], "wrong replay ID")
            for ver in ("30", "27"):
                ans = row[ver]
                for arm in ALL:
                    t = by[arm, i]
                    if arm.startswith(ver+"-") and hit(t):
                        require(ans["status"] == t["status"] and ans.get("proof") == t.get("proof_sha256")
                                and ans.get("size") == t.get("trace_bytes"), "replay did not match")
                if ans["status"] in ("UNKNOWN", "TIMEOUT"):
                    continue
                require(ans["status"].lower() == cases[i]["result"], "unscored disagreement")
                if ans["status"] == "SAT":
                    require(len(bytes.fromhex(ans["assignment_le"])) == (cases[i]["n"]+7)//8,
                            "incomplete replay model")
                elif "duplicate_of" in ans:
                    require(ver == "27" and ans["duplicate_of"] == "30"
                            and row["30"]["proof"] == ans["proof"], "different replay proof")
                else:
                    require(ans["strict"]["rup"] > 0 and SHA.fullmatch(ans["proof"]), "missing replay")
