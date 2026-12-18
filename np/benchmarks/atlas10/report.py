"""Generate the matched Atlas 1.0 report using only committed rows."""
from collections import Counter
import json

from .panel import HERE
from .run import CONFIGS

LABELS = {"cadical":"CaDiCaL 3.1.0","kissat":"Kissat 4.0.4","ae":"AE-Kissat-MAB",
          "atlas":"Atlas + CaDiCaL","atlas-factor":"Atlas + CaDiCaL factor","atlas-ae":"Atlas + AE"}
ENGINES = tuple(LABELS)
ARMS = ENGINES[3:]


def read(name):
    return json.loads((HERE/name).read_bytes())


def records():
    return [r for i in (0,1) for r in read(f"results10-{i}.json")["records"]]


def solved(r):
    return r["status"] in ("SAT","UNSAT")


def comparison(rows, engine, reference):
    a = {x["gbd"]:x for x in rows if x["engine"]==engine}
    b = {x["gbd"]:x for x in rows if x["engine"]==reference}
    if len(a)!=80 or a.keys()!=b.keys():
        raise ValueError("unmatched comparisons")
    wins = [a[g] for g in a if solved(a[g]) and not solved(b[g])]
    losses = [b[g] for g in a if solved(b[g]) and not solved(a[g])]
    both = sum(solved(a[g]) and solved(b[g]) for g in a)
    delta = sum(b[g]["par2"]-a[g]["par2"] for g in a)
    return wins, losses, both, 80-both-len(wins)-len(losses), delta


def describe(row):
    if row["stage"]=="front":
        return row["path"]
    if row["stage"]=="applied":
        return "IR" if row["ir_nodes"] else ("slice" if row["slice"] else "block")
    return "fallback"


def cell(row):
    if not solved(row):
        return {"CHECK_TIMEOUT":"CT","TIMEOUT":"TO"}.get(row["status"],row["status"])
    t = row["seconds"]
    s = f"{t:.3f}" if t<1 else f"{t:.2f}"
    return s if describe(row)=="fallback" else f"**{s}** {describe(row)}"


def render():
    rows = records()
    cases = read("selection.json")["instances"]
    by = {(r["gbd"],r["engine"]):r for r in rows}
    if set(CONFIGS)!=set(ENGINES) or len(by)!=len(rows) or len(by)!=len(cases)*len(ENGINES):
        raise ValueError("missing or duplicate trials")
    out = ["# Atlas 1.0 on held-out Main 2026 instances","",
           "The [protocol and source hashes](README.md) cover 80 new inputs across 63 family labels. "
           "Each configuration had one run per input. Lower PAR-2 is better. "
           "The 60 s solver limit includes dispatch, conversion and proof assembly. "
           "Each uncredited run costs 120 s. Checking has a separate 300 s deadline.","",
           "| Configuration | SAT | UNSAT | Verified | PAR-2 sum (s) | Check time (s) | Peak (GiB) |",
           "|---|---:|---:|---:|---:|---:|---:|"]
    for engine in ENGINES:
        r = [x for x in rows if x["engine"]==engine]
        hits = Counter(x["status"] for x in r)
        total = sum(x["par2"] for x in r)
        check = sum(x.get("check_s",0) for x in r)
        peak = max(x["peak"] for x in r)/2**30
        out.append(f'| {LABELS[engine]} | {hits["SAT"]} | {hits["UNSAT"]} | {sum(map(solved,r))}/80 | '
                   f'{total:,.2f} | {check:,.2f} | {peak:.2f} |')
    out.extend(["","The peak is the maximum single-job cgroup usage across solving and checking. "
                "Check time includes recorded checker timeouts.","",
                "## Paired outcomes","",
                "Wins and losses count cases solved by exactly one side. "
                "A positive saving is a lower PAR-2 sum for the first configuration.","",
                "| First | Reference | Wins | Losses | Both | Neither | Saved (s) |",
                "|---|---|---:|---:|---:|---:|---:|"])
    pairs = [("atlas","cadical"),("atlas-factor","atlas"),("atlas-ae","ae"),
             ("atlas-ae","atlas"),("atlas","kissat"),("atlas-ae","kissat")]
    for engine,ref in pairs:
        w,l,b,n,d = comparison(rows,engine,ref)
        out.append(f"| {LABELS[engine]} | {LABELS[ref]} | {len(w)} | {len(l)} | {b} | {n} | {d:+.2f} |")
    out.extend(["","## Routes and failures",""])
    for engine in ARMS:
        r = [x for x in rows if x["engine"]==engine]
        stages = Counter(x.get("stage","error") for x in r)
        hits = Counter(describe(x) for x in r if solved(x))
        def counts(c):
            return ", ".join(f"{key} {c[key]}" for key in sorted(c))
        out.append(f"- {LABELS[engine]} recorded {counts(stages)}. Verified paths were {counts(hits)}.")
    out.append("")
    for engine in ENGINES:
        failures = Counter(r["status"] for r in rows if r["engine"]==engine and not solved(r))
        out.append(f"- {LABELS[engine]} recorded {counts(failures)}.")
    out.extend(["","## All 80 instances","",
                "Cells give solve seconds, TO for solver timeout, CT for checker timeout or the recorded failure. "
                "Bold times identify direct frontend answers or completed certified rewrites. "
                "A, F and E use the Atlas frontend with plain CaDiCaL, factored CaDiCaL or AE fallback. "
                "Every applied rewrite goes to plain CaDiCaL.","",
                "| Family | GBD | Truth | CaDiCaL | Kissat | AE | A | F | E |",
                "|---|---|---|---:|---:|---:|---:|---:|---:|"])
    for c in sorted(cases,key=lambda x:(x["family"],x["gbd"])):
        g = c["gbd"]
        times = " | ".join(cell(by[g,e]) for e in ENGINES)
        out.append(f'| {c["family"]} | `{g[:8]}` | '
                   f'{c["result"].upper()} | {times} |')
    out.extend(["","[Selection](selection.json) · [Frozen source and binary digests](freeze.json) · "
                "[Input hashes 0](inputs0.json) · [Input hashes 1](inputs1.json) · "
                "[Trials 0](results10-0.json) · [Trials 1](results10-1.json)",""])
    return "\n".join(out)


if __name__=="__main__":
    (HERE/"RESULTS.md").write_text(render(),encoding="utf-8",newline="\n")
