"""Audit and render the frozen long comparison offline without consulting any solver."""
from collections import Counter, defaultdict
from datetime import datetime
import json
import math
import re
from statistics import mean

from .long_run import HERE, ARMS, FREEZE, PLAN_HASH, SOLVE, CHECK, cases, order, plan, sha

LABELS = {
    "cadical": "CaDiCaL 3.1.0", "kissat": "Kissat 4.0.4", "ae": "AE-Kissat-MAB",
    "atlas121-cadical": "1.2.1 + CaDiCaL", "atlas13-cadical": "1.3 + CaDiCaL",
    "atlas13-kissat": "1.3 + Kissat", "atlas13-ae": "1.3 + AE",
}
CURRENT, PREVIOUS = "atlas13-cadical", "atlas121-cadical"
PAIRS = [(CURRENT, PREVIOUS)] + [("atlas13-" + engine, engine) for engine in ARMS[:3]]
FALLBACKS = [("atlas13-ae", CURRENT), ("atlas13-kissat", CURRENT), ("atlas13-ae", "atlas13-kissat")]
CREDIT = ("SAT", "UNSAT")


def read(name):
    return json.loads((HERE / name).read_bytes())


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def verify_trial(case, arm, r):
    key = case["gbd"], arm
    require((r["gbd"], r["engine"]) == key and r["family"] == case["family"], key)
    require(r["status"] in (*CREDIT, "TIMEOUT", "CHECK_TIMEOUT", "CHECK_ERROR",
                             "ERROR", "OOM", "CHECK_OOM", "UNKNOWN"), key)
    require(math.isfinite(r["seconds"]) and r["seconds"] >= 0 and r["peak"] > 0, key)
    require(bool(r["oom"]) == (r["status"] in ("OOM", "CHECK_OOM")), key)
    require(r["par2"] == score(r, SOLVE), key)
    if r["status"] not in CREDIT:
        return
    require(r["status"].lower() == case["result"], key)
    require(r["seconds"] <= SOLVE and 0 <= r["check_s"] <= CHECK, key)
    require(re.fullmatch(r"[a-f0-9]{64}", r["sha256"]), key)
    mode = "auto" if "-" in arm else "stock"
    backend = arm.split("-")[-1]
    require(r["mode"] == mode and r["requested"] == backend, key)
    if r["stage"] == "front":
        require(r.get("path") and mode == "auto", key)
        backend = "front"
    elif r["stage"] == "applied":
        require(mode == "auto" and r["additions"] > 0, key)
        backend = "cadical"
    require(r["backend"] == backend, key)
    cert = "DRAT" if backend in ("ae", "kissat") else "LRAT"
    if r["status"] == "UNSAT":
        require(r["proof_bytes"] > 0 and r["certificate"] == cert, key)
    else:
        require(r["certificate"] == "model", key)


def archive():
    receipts = read("long_receipts.json")
    freeze = sha(FREEZE)
    require(receipts["freeze_sha256"] == freeze and receipts["plan_sha256"] == PLAN_HASH, "freeze")
    by = {}
    for i, receipt in zip(range(2), receipts["shards"], strict=True):
        filename = f"long_results{i}.json"
        inputs = f"long_inputs{i}.json"
        require(receipt["shard"] == i and receipt["file"] == filename, "shard")
        require(sha(HERE / filename) == receipt["sha256"], "archive digest")
        require(sha(HERE / inputs) == receipt["inputs_sha256"], "input digest")
        lock = read(inputs)
        require((lock["plan"], lock["freeze"], lock["shard"]) == (PLAN_HASH, freeze, i), "input lock")
        for a, b in zip(cases(i), lock["instances"], strict=True):
            require(all(b[k] == v for k, v in a.items()), a["gbd"])
        result = read(filename)
        env = result["environment"]
        require(env["freeze"] == freeze and env["shard"] == i and
                env["inputs"] == receipt["inputs_sha256"], "environment")
        require(len(set(env["cpus"])) == len(env["cpus"]) == 10, "lanes")
        require(len(result["records"]) == receipt["trial_log_lines"], "log count")
        expected = [(c, arm) for c in cases(i) for arm in order(c["gbd"])]
        cores, lanes = {}, defaultdict(list)
        for (c, e), r in zip(expected, result["records"], strict=True):
            g, cpu = c["gbd"], r["cpu"]
            require(cpu in env["cpus"] and cpu == cores.setdefault(g, cpu), "case affinity")
            verify_trial(c, e, r)
            require((g, e) not in by, "duplicate trial")
            by[g, e] = r
            lanes[cpu].append((datetime.fromisoformat(r["start"]), datetime.fromisoformat(r["end"])))
        for times in lanes.values():
            require(all(t <= u for t,u in times), "trial times")
            require(all(t[1] <= u[0] for t,u in zip(times, times[1:])), "overlap or order violation")
    require(len(by) == len(plan()) * len(ARMS) == 805, "coverage")
    return by


def solved(r, cutoff=SOLVE):
    return r["status"] in CREDIT and r["seconds"] <= cutoff


def score(r, cutoff):
    return r["seconds"] if solved(r, cutoff) else 2 * cutoff


def groups(by, engine):
    out = defaultdict(list)
    for (gbd, arm), row in by.items():
        if arm == engine:
            out[row["family"]].append(row)
    return dict(sorted(out.items()))


def summary(by, engine, cutoff):
    families = groups(by, engine)
    rows = [r for f in families.values() for r in f]
    correct = Counter(r["status"] for r in rows if solved(r, cutoff))
    return dict(sat=correct["SAT"], unsat=correct["UNSAT"], total=correct.total(),
                par2=math.fsum(score(r, cutoff) for r in rows),
                macro=mean(mean(score(r, cutoff) for r in group) for group in families.values()))


def paired(by, engine, ref, cutoff=SOLVE, family=None):
    pairs = [(r, by[g, ref]) for (g, arm), r in by.items()
             if arm == engine and (family is None or r["family"] == family)]
    wins = [a for a, b in pairs if solved(a, cutoff) and not solved(b, cutoff)]
    losses = [b for a, b in pairs if solved(b, cutoff) and not solved(a, cutoff)]
    both = sum(solved(a, cutoff) and solved(b, cutoff) for a, b in pairs)
    saved = math.fsum(score(b, cutoff) - score(a, cutoff) for a, b in pairs)
    return wins, losses, both, len(pairs) - len(wins) - len(losses) - both, saved


def route(r):
    if r.get("stage") == "front":
        return r["path"]
    if r.get("stage") == "applied":
        if r.get("action") == "pairs":
            return "pairs"
        return "IR" if r.get("ir_nodes") else ("slice" if r.get("slice") else "block")
    return "backend"


def cell(r):
    if not solved(r):
        return {"CHECK_TIMEOUT": "CT", "TIMEOUT": "TO"}.get(r["status"], r["status"])
    t = r["seconds"]
    s = f"{t:.3f}" if t < 1 else f"{t:.2f}"
    return s if route(r) == "backend" else f"**{s}** {route(r)}"


def counts(values):
    return ", ".join(f"{key} {n}" for key, n in sorted(Counter(values).items())) or "none"


def comparison_table(by, cutoff):
    lines = ["| First | Reference | Wins | Losses | Both | Neither | Saved PAR-2 (s) |",
             "|---|---|---:|---:|---:|---:|---:|"]
    for engine, ref in PAIRS + FALLBACKS:
        w, l, b, n, s = paired(by, engine, ref, cutoff)
        lines.append(f"| {LABELS[engine]} | {LABELS[ref]} | {len(w)} | {len(l)} | {b} | {n} | {s:+,.2f} |")
    return lines


def family_tables(by, cutoff):
    families = {e: groups(by, e) for e in ARMS}
    lines = ["| Family | n | C | K | AE | Prev | A-C | A-K | A-AE |",
             "|---|---:|---:|---:|---:|---:|---:|---:|---:|"]
    pairs = ["| Family | A-C vs Prev | A-C vs C | A-K vs K | A-AE vs AE |",
             "|---|---:|---:|---:|---:|"]
    for family, rows in families[CURRENT].items():
        def entry(rs):
            value = mean(score(r, cutoff) for r in rs)
            precision = 4 if value < 0.1 else 2
            return f"{sum(solved(r, cutoff) for r in rs)} / {value:.{precision}f}"
        cells = " | ".join(entry(families[e][family]) for e in ARMS)
        lines.append(f"| {family} | {len(rows)} | {cells} |")
        values = []
        for e, ref in PAIRS:
            w, l, *_ = paired(by, e, ref, cutoff, family)
            values.append(f"{len(w)} / {len(l)}")
        pairs.append(f"| {family} | " + " | ".join(values) + " |")
    return lines + ["", "Each pair below gives **wins / losses** for the first arm.", ""] + pairs


def render(by):
    w, l, b, n, s = paired(by, CURRENT, PREVIOUS)
    out = ["# Atlas 1.3 long evaluation", "",
           f"The primary comparison at fixed CaDiCaL produced **{len(w)} {'win' if len(w)==1 else 'wins'} "
           f"and {len(l)} {'loss' if len(l)==1 else 'losses'}** "
           f"against 1.2.1, with {b} shared solves and {n} shared misses. "
           f"Total PAR-2 saving was {s:+,.2f} seconds.", "",
           "See the [interpretation](FINDINGS.md) for attribution and research priorities. "
           "Open the [offline comparison](compare.html) locally to filter cases and compare any two arms.", "",
           "The [protocol](LONG.md) reserved 115 historical inputs with 16 family labels absent "
           "from the 2025 and 2026 metadata. All seven configurations ran on every input. "
           "Each case used one physical core for all arms, in a predetermined order. "
           "Seed zero and a single observation per cell limit timing comparisons. "
           "Label separation cannot establish that the mathematics or solver training data are independent.", "",
           "## Primary cutoff of 300 seconds", "",
           "The totals include dispatch and proof assembly. Verified answers earn their solver wall time. "
           "Every miss costs 600 seconds. The family mean gives each of the 16 families one vote "
           "after averaging PAR-2 within each family. Lower is better for both PAR-2 columns. "
           "Checking is timed separately. Peak is the largest per-job cgroup memory peak, including verification.", "",
           "| Configuration | SAT | UNSAT | Total | PAR-2 sum (s) | Family mean (s) | Check (s) | Peak GiB |",
           "|---|---:|---:|---:|---:|---:|---:|---:|"]
    for e in ARMS:
        a = summary(by, e, SOLVE)
        rows = [r for (g, arm), r in by.items() if arm == e]
        check = sum(r.get("check_s", 0) for r in rows)
        peak = max(r["peak"] for r in rows) / 2**30
        out.append(f"| {LABELS[e]} | {a['sat']} | {a['unsat']} | **{a['total']}** | "
                   f"{a['par2']:,.2f} | {a['macro']:.2f} | {check:,.2f} | {peak:.2f} |")
    out += ["", "Wins and losses count exclusive verified solves. Positive savings favour the first arm. "
            "The final three comparisons explore fallback differences.", ""] + comparison_table(by, SOLVE)
    out += ["", "## Verification and attribution", "",
            "| Configuration | Model | LRAT | DRAT | Solve timeout | Solve OOM | Check timeout | Check OOM | Check error | Other misses |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for e in ARMS:
        cnt = Counter(r["certificate"] if solved(r) else r["status"] for (g,a),r in by.items() if a == e)
        out.append(f"| {LABELS[e]} | {cnt['model']} | {cnt['LRAT']} | {cnt['DRAT']} | {cnt['TIMEOUT']} | "
                   f"{cnt['OOM']} | {cnt['CHECK_TIMEOUT']} | {cnt['CHECK_OOM']} | {cnt['CHECK_ERROR']} | "
                   f"{cnt['UNKNOWN'] + cnt['ERROR']} |")
    out += ["", "Every successful rewrite used CaDiCaL. Direct frontend answers and rewrites "
            "are identified from the recorded stages. A backend-only win cannot establish "
            "a new inference from the frontend.", ""]
    for e in ARMS[3:]:
        rows = [r for (g, arm), r in by.items() if arm == e]
        out.append(f"- **{LABELS[e]}** recorded {counts(r.get('stage', 'unreported') for r in rows)}. "
                   f"Verified routes were {counts(route(r) for r in rows if solved(r))}.")
    unresolved = Counter(c["result"] for c in plan() if not any(solved(by[c["gbd"], e]) for e in ARMS))
    out += ["", f"All seven arms missed {unresolved.total()} inputs "
            f"({unresolved['sat']} SAT and {unresolved['unsat']} UNSAT).",
            "", "### Exclusive solves at 300 seconds", ""]
    for e, ref in PAIRS:
        wins, losses, *_ = paired(by, e, ref)
        def describe(rows):
            return ", ".join(f"`{r['gbd'][:8]}` {r['family']} ({route(r)}, {r['seconds']:.3f} s)"
                             for r in sorted(rows, key=lambda x: x["gbd"])) or "none"
        out += [f"**{LABELS[e]} versus {LABELS[ref]}**", "",
                f"- Wins were {describe(wins)}.", f"- Losses were {describe(losses)}.", ""]
    out += ["## Family breakdown at 300 seconds", "",
            "Cells give **solved / mean PAR-2 seconds**. C, K and AE stand for the three stock engines. "
            "Prev uses 1.2.1 with CaDiCaL. A-C, A-K and A-AE use 1.3 with the named fallback. "
            "Four families account for 78 of 115 cases, so the two weighting schemes can rank arms differently.",
            ""] + family_tables(by, SOLVE)
    out += ["", "## Secondary cutoff of 60 seconds", "",
            "This slice counts verified answers produced within 60 seconds in the same trials. "
            "It retains the 600-second checker allowance. Misses cost 120 seconds. "
            "The longer runs were never restarted to obtain this slice.", "",
            "| Configuration | SAT | UNSAT | Total | PAR-2 sum (s) | Family mean (s) |",
            "|---|---:|---:|---:|---:|---:|"]
    for e in ARMS:
        a = summary(by, e, 60)
        out.append(f"| {LABELS[e]} | {a['sat']} | {a['unsat']} | {a['total']} | "
                   f"{a['par2']:,.2f} | {a['macro']:.2f} |")
    out += [""] + comparison_table(by, 60)
    out += ["", "<details>", "<summary>Family breakdown at 60 seconds</summary>", ""]
    out += family_tables(by, 60)
    out += ["", "</details>", "", "## All 115 cases", "",
            "Cells show solve seconds at the primary cutoff. Bold times identify a direct "
            "frontend answer or a completed rewrite. TO means solver timeout and CT means checker timeout. "
            "The [input locks](long_inputs0.json) and [second shard](long_inputs1.json) contain the full GBD identifiers.",
            "", "| Family | GBD | Truth | C | K | AE | Prev | A-C | A-K | A-AE |",
            "|---|---|---|---:|---:|---:|---:|---:|---:|---:|"]
    for c in sorted(plan(), key=lambda c: (c["family"], c["gbd"])):
        g = c["gbd"]
        values = " | ".join(cell(by[g,e]) for e in ARMS)
        out.append(f"| {c['family']} | `{g[:8]}` | {c['result'].upper()} | {values} |")
    out += ["", "## Reproducibility", "",
            "[Selection](long_plan.json) · [Freeze](long_freeze.json) · [Receipts](long_receipts.json) · "
            "[Trials 0](long_results0.json) · [Trials 1](long_results1.json) · [Report code](long_report.py)", "",
            "The archives contain per-trial certificate digests, statuses, timings and memory observations. "
            "The workers removed temporary proofs and models after checking. Regenerate these tables "
            "from the archives with `python -m np.benchmarks.atlas13.long_report`.", ""]
    return "\n".join(out)


def dashboard(by):
    """Update only the embedded results in the offline comparison."""
    text = (HERE / "compare.html").read_text(encoding="utf-8")
    head, marker, tail = text.partition('<script type="application/json" id="panel">')
    _, close, body = tail.partition("</script>")
    require(marker and close, "dashboard markers")
    records = []
    for c in sorted(plan(), key=lambda c: (c["family"], c["gbd"])):
        trials = []
        for e in ARMS:
            r = by[c["gbd"], e]
            trials.append([r["status"], r["seconds"], r.get("check_s", 0), r["peak"],
                           r.get("stage", ""), route(r), r.get("certificate", "")])
        records.append([c["family"], c["gbd"], c["result"], c["filename"], trials])
    raw = json.dumps([list(LABELS.values()), records], separators=(",", ":")).replace("<", "\\u003c")
    return head + marker + raw + close + body


if __name__ == "__main__":
    by = archive()
    (HERE / "RESULTS.md").write_text(render(by), encoding="utf-8", newline="\n")
    (HERE / "compare.html").write_text(dashboard(by), encoding="utf-8", newline="\n")
