"""Audit archived evidence and regenerate the performance tables without rerunning solvers."""
from collections import Counter, defaultdict
from datetime import datetime
import hashlib
import json
import lzma
from pathlib import Path
from random import Random
import re
import sys

HERE = Path(__file__).resolve().parent
NEON = HERE.parents[1] / "research/neon"
POLICY = {
    "pilot": (1_800_000_000, 5, ("atlas", "cadical"), 1),
    "retired": (1_800_000_000, 30, ("atlas", "without"), 3),
    "fresh": (12_000_000_000, 60, ("atlas", "plain", "cadical", "kissat", "ae"), 1),
}
NAMES = {"atlas": "Atlas 0.4", "without": "Atlas --no-support", "plain": "Atlas --plain",
         "cadical": "CaDiCaL 3.1.0", "kissat": "Kissat 4.0.4", "ae": "AE-Kissat-MAB"}
OK = {"SAT", "UNSAT"}
FAIL = {"CHECK_TIMEOUT", "UNVERIFIED", "UNKNOWN", "ERROR", "TIMEOUT", "OOM"}


def require(test, message):
    if not test:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(name):
    return json.loads((HERE / f"{name}.json").read_bytes())


def populations():
    archive = json.loads((NEON / "support_census.json").read_bytes())["records"]
    selection, inputs, freeze = read("selection"), read("inputs"), read("freeze")
    chosen = selection["instances"]
    old = {r["family"] for r in archive}
    require(Counter(r["suite"] for r in archive) == {"main2025": 12, "blind25": 40}
            and len(old) == 32 and sorted(old) == selection["excluded_families"], "retired sets")
    require(len(chosen) == len(inputs["instances"]) == 60 and
            len({r["family"] for r in chosen} - old) == len({r["isohash"] for r in chosen}) == 60,
            "family or isohash duplication")
    require(Counter(r["result"] for r in chosen) == {"sat": 30, "unsat": 30}, "label balance")
    require(len({r["gbd"] for r in archive+chosen}) == 112, "GBD overlap")
    require(freeze["selection"] == inputs["selection"] == sha(HERE / "selection.json") and
            freeze["regression"] == sha(HERE / "regression.json") and
            freeze["selector"] == sha(HERE / "panel.py") and
            freeze["runner"] == sha(HERE / "run.py"), "manifest drift")
    for a, b in zip(chosen, inputs["instances"], strict=True):
        require(all(a[k] == b[k] for k in ("gbd", "family", "result")), "input substitution")
    regression = [("pilot" if r["suite"] == "main2025" else "retired", r) for r in archive]
    return regression, [("fresh", r) for r in inputs["instances"]]


def validate_record(r, reference, cpu):
    cap, deadline, engines, seeds = POLICY[r["suite"]]
    where = f"{r['gbd']}/{r['engine']}/{r['seed']}"
    require(r["cap"] == cap and r["deadline"] == deadline and r["engine"] in engines and
            r["seed"] in range(seeds) and r["cpu"] == cpu and r["family"] == reference["family"],
            f"trial policy {where}")
    status = r["status"]
    require(status in OK | FAIL and r["seconds"] >= 0 and
            bool(r["oom"]) == (status == "OOM"), f"outcome {where}")
    require(r["par2"] == (r["seconds"] if status in OK else 2 * deadline), f"PAR-2 {where}")
    if status in OK:
        require(r["claimed"] == status.lower() == reference.get("result", r["claimed"]) and
                0 <= r["check_seconds"] and r["seconds"] <= deadline and
                re.fullmatch("[0-9a-f]{64}", r["answer_sha256"]), f"answer {where}")
        if status == "UNSAT":
            kind = "DRAT" if r["engine"] in ("kissat", "ae") else "LRAT"
            require(r["exit_code"] == 20 and r["certificate"] == kind and r["trace_bytes"] and
                    re.fullmatch("[0-9a-f]{64}", r["proof_sha256"]), f"proof {where}")
        else:
            require(r["exit_code"] == 10 and r["certificate"] == "model", f"model {where}")


def validate(name, population):
    frozen, data = read("freeze"), read(name)
    meta = data["environment"]
    n = 10 if name == "fresh" else 24
    require(all(meta[k] == frozen[k] for k in ("tools", "sources", "runner", "reference")) and
            meta["order_seed"] == 410052 and meta["check_timeout"] == 300 and
            len(set(meta["cpus"])) == len(meta["cpus"]) == n and
            meta["inputs"] == {r["gbd"]: r["sha256"] for _, r in population}, "environment")
    if name == "fresh":
        require(meta["freeze"] == sha(HERE / "freeze.json") and
                meta["flags"] == read("regression")["environment"]["flags"], "fresh environment")
    rng = Random(meta["order_seed"])
    blocks = []
    for suite, item in population:
        _, _, engines, seeds = POLICY[suite]
        for seed in range(seeds):
            blocks.append((suite, item, seed, rng.sample(engines, len(engines))))
    rng.shuffle(blocks)
    expected = [(suite, item, seed, e, meta["cpus"][i % n])
                for i, (suite, item, seed, order) in enumerate(blocks) for e in order]
    last, labels = {}, defaultdict(set)
    for (suite, item, seed, e, cpu), r in zip(expected, data["records"], strict=True):
        require((suite, item["gbd"], seed, e) == (r["suite"], r["gbd"], r["seed"], r["engine"]),
                "missing, duplicated or reordered trial")
        validate_record(r, item, cpu)
        start, end = map(datetime.fromisoformat, (r["start"], r["end"]))
        require(last.get(cpu, start) <= start <= end, "overlap on the same core")
        last[cpu] = end
        if r["status"] in OK:
            labels[r["gbd"]].add(r["status"])
    require(all(len(s) == 1 for s in labels.values()), "conflicting validated answers")
    return data["records"]


def check_trace(rows):
    # Check the archived LRAT byte stream against all three independent replay records.
    raw = lzma.decompress((HERE / "crafted_extension.lrat.xz").read_bytes())
    proofs = [r for r in rows if r["engine"] == "atlas" and r["gbd"].startswith("6ff70a3a")]
    digest = hashlib.sha256(raw).hexdigest()
    require(len(proofs) == 3 and all(r["status"] == "UNSAT" and r["proof_sha256"] == digest
            and r["trace_bytes"] == len(raw) for r in proofs), "crafted proof hash")
    lines = raw.splitlines()
    with lzma.open(NEON / "crafted_original.lrat.xz") as f:
        for i in range(33262):
            require(lines[i] == f.readline().rstrip(), "changed support prefix")
    additions = width = top = 0
    for line in lines:
        tokens = line.split()
        if tokens[1] == b"d":
            continue
        additions += 1
        require(int(tokens[0]) == 11133828 + additions, "non-contiguous proof")
        clause = tokens[1:tokens.index(b"0", 1)]
        width = max(width, len(clause))
        top = max([top] + [abs(int(x)) for x in clause])
    require((additions, width, top) == (34554, 6, 42116) and lines[-1].split()[1] == b"0",
            "wrong addition count, width, variables or conclusion")


def table(headers, rows):
    return ["| " + " | ".join(map(str, cells)) + " |"
            for cells in (headers, ["---"] * len(headers), *rows)] + [""]


def score(rows, suite):
    engines = POLICY[suite][2]
    selected = [r for r in rows if r["suite"] == suite]
    by_engine = {e: {(r["gbd"], r["seed"]): r for r in selected if r["engine"] == e}
                 for e in engines}
    successes = {e: {p for p, r in a.items() if r["status"] in OK} for e, a in by_engine.items()}
    totals, comparisons = [], []
    atlas = successes["atlas"]
    for engine, results in by_engine.items():
        solved = successes[engine]
        counts = Counter(r["status"] for r in results.values())
        par2 = sum(r["par2"] for r in results.values())
        check = sum(r.get("check_seconds", 0) for r in results.values())
        peak = max(r["max_rss_bytes"] for r in results.values()) / 2**20
        other = len(results) - len(solved) - counts["TIMEOUT"] - counts["OOM"]
        totals.append([NAMES[engine], f"{len(solved)}/{len(results)}", counts["SAT"], counts["UNSAT"],
                       counts["TIMEOUT"], counts["OOM"], other, f"{par2:.3f}", f"{check:.3f}", f"{peak:.1f}"])
        if engine != "atlas":
            comparisons.append([NAMES[engine], len(atlas - solved), len(solved - atlas),
                                len(atlas & solved), len(results) - len(atlas | solved), len(atlas | solved)])
    lines = table(["Engine", "Verified", "SAT", "UNSAT", "Timeout", "OOM", "Other",
                   "PAR-2 s", "Check s", "Peak MiB"], totals)
    lines += table(["Compared with", "Atlas only", "Other only", "Both", "Neither", "Union"], comparisons)
    families = sorted({r["family"] for r in selected})
    details = []
    for family in families:
        sample = {(r["gbd"], r["seed"]) for r in selected if r["family"] == family}
        result = [family, len(sample)]
        if suite == "fresh":
            item = next(iter(sample))
            result += [item[0][:8]]
            for engine in engines:
                r = by_engine[engine][item]
                result.append(f"{r['status']} {r['seconds']:.3f}" if r["status"] in OK else r["status"])
        else:
            result.extend(len(sample & successes[e]) for e in engines)
        details.append(result)
    keys = ["Family", "Pairs"] + (["GBD prefix"] if suite == "fresh" else [])
    return lines + table(keys + [NAMES[e] for e in engines], details)


def screen_check(population):
    screen = read("screen")
    require(screen["freeze"] == sha(HERE/"freeze.json") and screen["script"] == sha(HERE/"screen.py"),
            "screen provenance")
    for (suite, item), row in zip(population, screen["records"], strict=True):
        n = row["sample"]
        header = 0 < row["vars"] <= 150000 and row["clauses"] >= 64 * row["vars"]
        require((suite, item["gbd"]) == (row["suite"], row["gbd"]) and
                0 <= row["sample_binary"] <= n <= 2048 and (header or n == 0) and
                row["passed"] == (n > 0 and 4*row["sample_binary"] >= 3*n) and
                len(row["seconds"]) == 5 and min(row["seconds"]) >= 0, "screen record")


def hypothetical(fresh, budget):
    """Stop when the first verified answer fits. No allowance for launch jitter."""
    times = {(r["gbd"], r["engine"]): r["seconds"] for r in fresh if r["status"] in OK}
    durations = []
    for gbd in sorted({r["gbd"] for r in fresh}):
        a = times.get((gbd, "atlas"), 120)
        k = times.get((gbd, "kissat"), 120)
        durations.append(a if a <= budget else budget+k if k <= 60-budget else 120)
    return sum(t <= 60 for t in durations), sum(durations)


def handoff_summary():
    archive = read("handoff")
    meta = archive["environment"]
    rows = archive["records"]
    require(meta["freeze"] == sha(HERE/"freeze.json") and meta["script"] == sha(HERE/"handoff.py") and
            [meta[k] for k in ("seed", "order_seed", "limit", "first", "cap")] ==
            [0, 410053, 30, 5, 1_800_000_000] and len(set(meta["cpus"])) == 20, "handoff settings")
    rng = Random(meta["order_seed"])
    cases = json.loads((HERE.parent/"blind25/selection.json").read_bytes())["instances"]
    engines = ["atlas", "kissat", "handoff"]
    plan = [(r, rng.sample(engines, 3)) for r in cases]
    rng.shuffle(plan)
    expected = [(case, e, meta["cpus"][i % 20]) for i, (case, order) in enumerate(plan) for e in order]
    for (case, engine, cpu), r in zip(expected, rows, strict=True):
        require((r["gbd"], r["family"], r["engine"], r["cpu"]) ==
                (case["gbd"], case["family"], engine, cpu), "handoff schedule")
        stages = r["stages"]
        first, last = stages[0], stages[-1]
        switch = engine == "handoff"
        require(len(stages) in (1, 2) and first["budget"] == (5 if switch else 30)
                and first["engine"] == ("atlas" if switch else engine), "first stage")
        if len(stages) == 2:
            require(switch and first["status"] == "TIMEOUT" and last["engine"] == "kissat" and
                    0 < last["budget"] <= 30 - first["seconds"], "unbudgeted retry")
        elapsed = last["seconds"] + (30-last["budget"] if len(stages) == 2 else 0)
        require(abs(r["seconds"]-elapsed) < 1e-6 and r["status"] == ("OOM" if r["oom"] else last["status"])
                and r["par2"] == (r["seconds"] if r["status"] in OK else 60), "handoff scoring")
        if r["status"] in OK:
            require(last["claimed"] == case["result"] == r["status"].lower() and
                    elapsed <= 30 and last["check_seconds"] >= 0 and
                    (last["claimed"] == "sat" or last["proof_sha256"]), "handoff check")
    totals = []
    for e in engines:
        records = [r for r in rows if r["engine"] == e]
        counts = Counter(r["status"] for r in records)
        total = counts["SAT"] + counts["UNSAT"]
        totals.append([NAMES.get(e, "Atlas 5 s then Kissat"), f"{total}/40", counts["SAT"],
                       counts["UNSAT"], counts["TIMEOUT"], counts["OOM"],
                       40-total-counts["TIMEOUT"]-counts["OOM"], f"{sum(r['par2'] for r in records):.3f}"])
    return table(["Engine", "Verified", "SAT", "UNSAT", "Timeout", "OOM", "Other", "PAR-2 s"], totals)


def generate(fresh=True):
    regression, panel = populations()
    records = validate("regression", regression)
    check_trace(records)
    lines = ["# Atlas 0.4 paired measurements", "",
             "Generated by [report.py](report.py) from the archived trial records. See the",
             "[protocol and interpretation](README.md) for what each control measures.", "",
             "PAR-2 sums solver wall time for verified answers and twice the solver limit",
             "for every other outcome. Check time is separate. Peak is the largest child",
             "RSS across solvers and checkers in a trial, then the maximum over trials.",
             "OOM denotes a cgroup kill. Other includes failed checks and solver errors.", "",
             "Each pair is one input and seed. A union gives both engines their full",
             "budgets. The per-family cells show verified counts on the two known sets",
             "and outcomes with solver seconds for verified answers on the fresh set.", ""]
    if fresh:
        measured = validate("fresh", panel)
        screen_check(regression + panel)
        records += measured
        lines += ["## Fresh families", ""] + score(records, "fresh")
        lines += ["## Exploratory timing simulation", "",
                  "Fresh records reused after scoring. Each row gives the first slot to",
                  "Atlas and the remaining time to Kissat. No switching overhead is charged.", ""]
        slots = [1, 4, 5, 10, 15, 20, 30, 45, 55]
        lines += table(["Atlas s", "Kissat s", "Estimated solves", "Estimated PAR-2 s"],
                       [[t, 60-t, count, f"{par:.3f}"] for t in slots
                        for count, par in [hypothetical(measured, t)]])
        lines += ["## Measured handoff on retired inputs", "",
                  "Separate post-score run with a 30 s shared budget, 1.8 GB and seed zero.", ""]
        lines += handoff_summary()
    lines += ["## Retired panel", ""] + score(records, "retired")
    lines += ["## Development pilot", ""] + score(records, "pilot")
    return "\n".join(lines)


if __name__ == "__main__":
    report = generate()
    output = HERE / "RESULTS.md"
    if sys.argv[1:] == ["--write"]:
        output.write_bytes(report.encode())
    elif sys.argv[1:]:
        raise SystemExit("use --write or no arguments")
    else:
        require(output.read_bytes() == report.encode(), "stale report")
        print("Verified archive metadata, trial schedules, proof identity and performance tables.")
