"""Validate checkpoints and publish the full paired panel or inspect live progress."""
import argparse
from collections import Counter, defaultdict
from datetime import datetime
import itertools
import json
from pathlib import Path
import re
from statistics import median

from .data import SELECTION_HASH, HERE, LOCK, locked, selection, sha
from .run import DEFAULT, REVISION, SOURCES, atomic_write, digest, schedule
from .trial import BUDGET, ENGINES, TIMEOUT

SOLVED = {"SAT","UNSAT"}
UNSOLVED = {"TIMEOUT","UNKNOWN","ERROR","CHECK_TIMEOUT","UNVERIFIED"}
LABEL = {"cadical":"CaDiCaL 3.1.0", "plain":"Atlas plain", "atlas":"Atlas 0.2",
         "kissat":"Kissat 4.0.4", "ae":"AE-Kissat-MAB"}
TARGET = "atlas"


def validate(row, task, expected):
    if (row["gbd"],row["seed"],row["engine"]) != task:
        raise ValueError("trial order does not match the predeclared schedule")
    if row["limit"] != BUDGET*1_000_000 or not 0 < row["solve_peak_bytes"] <= row["peak_bytes"]:
        raise ValueError("invalid job memory accounting")
    # Keep the OS high-water mark verbatim, including failed allocations.
    # An over-limit peak must never earn solve credit.
    if row["peak_bytes"] > row["limit"] and row["status"] in SOLVED:
        raise ValueError("credited result exceeds job budget")
    if not 0 <= row["seconds"] or row["finished"] < row["started"]:
        raise ValueError("invalid time")
    status = row["status"]
    if status in SOLVED:
        method = "model" if status=="SAT" else ("DRAT" if task[2] in ("kissat","ae") else "LRAT")
        if (row["claimed"] != expected or status != expected.upper() or row["certificate"] != method
                or row["exit_code"] != (10 if status == "SAT" else 20)
                or row["check_seconds"] < 0 or row["par2"] != row["seconds"] or row["seconds"] > TIMEOUT
                or not re.fullmatch("[a-f0-9]{64}",row["answer_sha256"])):
            raise ValueError("inconsistent checked result")
        if status=="UNSAT" and not (row["trace_bytes"] and re.fullmatch("[a-f0-9]{64}",row["proof_sha256"])):
            raise ValueError("missing proof metadata")
    elif status not in UNSOLVED or row["par2"] != 2*TIMEOUT:
        raise ValueError("invalid unsolved result")


def metrics(records):
    counts = Counter(r["status"] for r in records)
    times = [r["seconds"] for r in records if r["status"] in SOLVED]
    n = len(records)
    penalty = sum(r["par2"] for r in records)
    freq = Counter(r["gbd"] for r in records if r["status"] in SOLVED)
    return dict(trials=n, verified=len(times), sat=counts["SAT"], unsat=counts["UNSAT"],
                timeouts=counts["TIMEOUT"], other=n-len(times)-counts["TIMEOUT"],
                outcomes=dict(sorted(counts.items())), instances_solved=len(freq),
                instances_all_seeds=sum(x==3 for x in freq.values()),
                par2_sum=round(penalty,6), par2_mean=round(penalty/n,6) if n else None,
                solved_median_seconds=median(times) if times else None,
                check_seconds=round(sum(r.get("check_seconds",0) for r in records),6),
                solver_job_peak_bytes=max((r["solve_peak_bytes"] for r in records), default=0),
                total_job_peak_bytes=max((r["peak_bytes"] for r in records), default=0))


def paired(records, a, b):
    # Missing counterparts must never be scored as losses, even in live reports.
    lookup = {(r["gbd"],r["seed"],r["engine"]):r for r in records}
    wins = losses = both = neither = shared_timeouts = faster = slower = ties = 0
    delta = 0
    for (gbd,seed,engine), x in lookup.items():
        if engine != a or (gbd,seed,b) not in lookup:
            continue
        y = lookup[gbd,seed,b]
        w, l = x["status"] in SOLVED, y["status"] in SOLVED
        delta += x["par2"] - y["par2"]
        if w and l:
            both += 1
            faster += x["seconds"] < y["seconds"]
            slower += x["seconds"] > y["seconds"]
            ties += x["seconds"] == y["seconds"]
        elif w:
            wins += 1
        elif l:
            losses += 1
        else:
            neither += 1
            shared_timeouts += x["status"] == y["status"] == "TIMEOUT"
    return dict(left=a, right=b, pairs=wins+losses+both+neither, wins=wins, losses=losses,
                both_verified=both, neither=neither, shared_timeouts=shared_timeouts,
                faster_on_both=faster, slower_on_both=slower, ties_on_both=ties,
                par2_delta=round(delta,6))


def group(rows):
    by_engine = {e:metrics([r for r in rows if r["engine"]==e]) for e in ENGINES}
    pairs = [paired(rows,a,b) for a,b in itertools.combinations((TARGET,*(e for e in ENGINES if e != TARGET)),2)]
    return dict(engines=by_engine, paired=pairs)


def analyze(environment, rows, complete=True):
    cfg = environment["configuration"]
    plan = schedule()
    if (cfg["revision"] != REVISION or cfg["schedule_sha256"] != digest(plan)
            or cfg["selection_sha256"] != SELECTION_HASH or cfg["input_lock_sha256"] != sha(LOCK)
            or cfg["sources"] != {f:sha(HERE/f) for f in SOURCES}):
        raise ValueError("source, lock or schedule mismatch")
    if len(rows)>len(plan) or complete and len(rows)!=len(plan):
        raise ValueError("incomplete or oversized results")
    locked()
    items = {x["gbd"]:x for x in selection()["instances"]}
    families, seeds = defaultdict(list), defaultdict(list)
    for i, row in enumerate(rows):
        if row["index"] != i+1:
            raise ValueError("missing, repeated or reordered checkpoint")
        if i and row["started"] < rows[i-1]["finished"]:
            raise ValueError("overlapping or reversed worker times")
        meta = items[row["gbd"]]
        validate(row,plan[i],meta["result"])
        families[meta["family"]].append(row)
        seeds[row["seed"]].append(row)
    return dict(total=group(rows),
                families={k:group(v) for k,v in sorted(families.items())},
                seeds={str(k):group(v) for k,v in sorted(seeds.items())})


def snapshot(directory, complete=False):
    environment = json.loads((directory/"environment.json").read_bytes())
    rows = [json.loads(p.read_bytes()) for p in sorted(directory.glob("[0-9][0-9][0-9][0-9].json"))]
    if complete and json.loads((directory/"complete.json").read_bytes())["count"] != len(rows):
        raise ValueError("missing completion marker")
    return dict(environment=environment,records=rows,summary=analyze(environment,rows,complete))


def markdown(report):
    result, records = report["summary"], report["records"]
    duration = datetime.fromisoformat(records[-1]["finished"]) - datetime.fromisoformat(records[0]["started"])
    lines = ["# Atlas 0.2 blind panel results", "",
             "All 40 selected [2025 Main Track](https://satcompetition.github.io/2025/downloads.html) "
             "inputs ran under three seeds and five engines. The solve deadline was 30 s. "
             "The peak is Windows Job Object committed memory in decimal MB. It includes the worker. "
             "The second peak also includes independent checking. See the [protocol](README.md) "
             "and [per-trial records](results.json).", "",
             f"The first through last worker spanned {str(duration).split('.')[0]}.", "",
             "## All 120 trials per engine", "",
             "| Engine | Verified | SAT | UNSAT | Timeout | Other misses | Mean PAR-2 (s) | Sum PAR-2 (s) | Peak solve / overall (MB) |",
             "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"]
    overall = result["total"]["engines"]
    for engine in sorted(ENGINES,key=lambda e:overall[e]["par2_sum"]):
        m = overall[engine]
        lines.append(f"| {LABEL[engine]} | {m['verified']} | {m['sat']} | {m['unsat']} | {m['timeouts']} | "
                     f"{m['other']} | {m['par2_mean']:.3f} | {m['par2_sum']:.2f} | "
                     f"{m['solver_job_peak_bytes']/1e6:.1f} / {m['total_job_peak_bytes']/1e6:.1f} |")
    lines += ["","## Paired decisions","",
              "A win means only the left solver verified an answer on that input and seed. "
              "Both and neither refer to verified answers. Shared timeouts are a subset of neither. "
              "A negative PAR-2 difference favors the left solver.","",
              "| Left | Right | Wins | Losses | Both | Neither | Shared timeouts | Left faster on both | PAR-2 difference (s) |",
              "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"]
    for p in result["total"]["paired"]:
        lines.append(f"| {LABEL[p['left']]} | {LABEL[p['right']]} | {p['wins']} | {p['losses']} | "
                     f"{p['both_verified']} | {p['neither']} | {p['shared_timeouts']} | "
                     f"{p['faster_on_both']} | {p['par2_delta']:.2f} |")
    lines += ["","## Verified out of six per family","",
              "Each row covers two inputs and three seeds. The selection puts only one verdict "
              "in each family. Seeds are repeated trials on the same inputs. "
              "The JSON also includes every family and seed breakdown of the paired comparisons.","",
              "| Family | Label | "+" | ".join(LABEL.values())+" |","| --- | --- |"+" ---: |"*5]
    items = selection()["instances"]
    for family,g in result["families"].items():
        expect = next(x["result"] for x in items if x["family"]==family)
        counts = " | ".join(str(g["engines"][e]["verified"]) for e in ENGINES)
        lines.append(f"| {family} | {expect.upper()} | {counts} |")
    lines += ["","## Stability across seeds","",
              "| Engine | Seed 0 | Seed 1 | Seed 2 | Distinct inputs solved | Solved on all three seeds |",
              "| --- | ---: | ---: | ---: | ---: | ---: |"]
    for engine in ENGINES:
        counts = " | ".join(str(g["engines"][engine]["verified"]) for g in result["seeds"].values())
        m = overall[engine]
        lines.append(f"| {LABEL[engine]} | {counts} | {m['instances_solved']} | {m['instances_all_seeds']} |")
    above = [r for r in records if r["peak_bytes"] > r["limit"]]
    if above:
        lines += ["", "## Memory accounting", "",
                  f"Windows recorded a peak above the configured 1,800 MB on {len(above)} trials. "
                  "All received zero credit. Peaks are reported as measured, without clipping. "
                  "The per-trial records include both the requested cap and observed peak."]
    errors = [r for r in records if r["status"] in UNSOLVED-{"TIMEOUT"}]
    if errors:
        lines += ["","## Other misses","",
                  "These outcomes earned no solve credit. Each cost 60 s of PAR-2.","",
                  "| Trial | Family | Seed | Engine | Outcome | Exit code | Peak (MB) |",
                  "| ---: | --- | ---: | --- | --- | ---: | ---: |"]
        for r in errors:
            family = next(i["family"] for i in items if i["gbd"]==r["gbd"])
            lines.append(f"| {r['index']} | {family} | {r['seed']} | {LABEL[r['engine']]} | "
                         f"{r['status']} | {r['exit_code']} | {r['peak_bytes']/1e6:.1f} |")
    return "\n".join(lines)+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=DEFAULT)
    parser.add_argument("--publish", type=Path)
    parser.add_argument("--verify", type=Path, help="recompute an archived summary offline")
    args = parser.parse_args()
    if args.verify:
        report = json.loads((args.verify/"results.json").read_bytes())
        if analyze(report["environment"],report["records"]) != report["summary"]:
            raise ValueError("incorrect report")
        if (args.verify/"RESULTS.md").read_text(encoding="utf-8") != markdown(report):
            raise ValueError("incorrect rendered report")
    else:
        report = snapshot(args.directory, complete=bool(args.publish))
    if args.publish:
        args.publish.mkdir(parents=True,exist_ok=True)
        atomic_write(args.publish/"results.json",report)
        (args.publish/"RESULTS.md").write_text(markdown(report),encoding="utf-8",newline="\n")
    rows = report["records"]
    print(len(rows), "of",len(schedule()),"trials")
    for e,m in report["summary"]["total"]["engines"].items():
        print(e, m["outcomes"], "sum PAR-2",m["par2_sum"],"peak bytes",m["total_job_peak_bytes"])


if __name__ == "__main__":
    main()
