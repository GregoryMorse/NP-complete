"""Audit the published selection, independent content locks and all scheduled trials."""
from collections import Counter
import json
import re

from np.benchmarks.atlas26.report import ENGINES, SHA
from np.benchmarks.atlas33.audit import digest, require
from .paired import Panel
from .select_cases import BROAD, FOCUS, HERE, OMIT, previous, prior, rank, retired

FREEZE = "bf36b0f70fd010ccacad2e82d5af343e13055d87a12b216ce88efbf0b614730e"
LOCKS = ("9a025804ba66738526eef742b613683e0128ce91cbe20c47ac77f5e8ee8cbe7b",
         "d8ef759b4d1cbfbeebd90a2f827aece3ef13fbe0468f53a56f9575f376aa716d")
RELEASE = "ac85fc1d7d36254391cc30fd29a7906964d5a8fe"
PANEL = Panel(HERE, "30", "31", ENGINES)


def read(name):
    return json.loads((HERE/(name+".json")).read_bytes())


def audit_inputs():
    plan, selected = read("freeze"), read("selection")
    old = read("../atlas33/freeze")
    require(digest(HERE/"freeze.json") == FREEZE and plan["release"] == RELEASE
            and plan["control"] == old["release"] and tuple(plan["arms"]) == PANEL.arms,
            "freeze changed")
    for key, name in (("selection", "selection"), ("prior_hashes", "retired")):
        require(digest(HERE/f"{name}.json") == plan[key], "draw changed")
    for name in ("run.py", "select_cases.py", "replay.py", "../atlas33/strict.py"):
        src = (HERE/name).resolve()
        require(digest(src) == plan["sources"][src.relative_to(HERE.parents[2]).as_posix()],
                "study code changed")
    for name, value in old["binaries"].items():
        if name != "27":
            require(plan["binaries"][name] == value, "reference binaries changed")
    require(plan["sources"]["old/np/native_sat/route.py"] == old["sources"]["np/native_sat/route.py"],
            "control controller changed")
    require(selected["sources"] == {previous.SOURCE+str(y): h for y, h in previous.DIGESTS.items()},
            "metadata drift")
    locks = prior()
    require(selected["excluded_locks"] == [p.relative_to(HERE.parent).as_posix() for p in locks],
            "earlier locks changed")
    excluded = {h for p in locks for h in re.findall("[0-9a-f]{32}", p.read_text(encoding="utf-8"))}
    raw = set(read("retired"))
    require(sorted(raw) == retired() and len(raw) == 576, "retired content changed")
    compressed, cases = set(), []
    for shard, indices in enumerate(plan["shards"]):
        lock = read(f"inputs{shard}")
        require(digest(HERE/f"inputs{shard}.json") == LOCKS[shard] and lock["plan"] == FREEZE
                and lock["shard"] == shard, "input receipt mismatch")
        for i, c in zip(indices, lock["instances"], strict=True):
            require(i == len(cases) and all(c[k] == v for k, v in selected["instances"][i].items()),
                    "case differs from selection")
            g, h = c["gbd"], c["isohash"]
            require(all(re.fullmatch("[0-9a-f]{32}", x) and x not in excluded for x in (g, h)),
                    "reused identifier or isohash")
            excluded.update((g, h))
            require(c["result"] in ("sat", "unsat") and c["family"] in (FOCUS if shard else BROAD)
                    and not OMIT.search(c["filename"]),
                    "case outside draw")
            require(SHA.fullmatch(c["sha256"]) and SHA.fullmatch(c["xz_sha256"])
                    and c["sha256"] not in raw and c["xz_sha256"] not in compressed,
                    "invalid or repeated formula digest")
            raw.add(c["sha256"])
            compressed.add(c["xz_sha256"])
            cases.append(c)

    require([c["stratum"] for c in cases] == ["broad"]*32 + ["focus"]*29, "sample size changed")
    for rows in (cases[:32], cases[32:]):
        require(rows == sorted(rows, key=rank), "draw order changed")
    require(Counter(c["family"] for c in cases[32:]) ==
            Counter({k: min(cap, selected["remaining"][k]) for k, cap in FOCUS.items()}),
            "focus quota changed")
    return cases, plan


def checked():
    cases, plan = audit_inputs()
    by = PANEL.validate(cases, plan, PANEL.records(cases, plan, read("receipts")))
    PANEL.audit_replay(cases, plan, by)
    return cases, plan, by
