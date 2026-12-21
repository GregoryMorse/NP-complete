"""Recompute the workload report from the two input locks and per-trial records."""
from collections import Counter, defaultdict
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ARMS = ("cadical","kissat","ae")
NAMES = ("CaDiCaL","Kissat","AE")
ANSWERS = {"SAT","UNSAT"}


def read(name):
    return json.loads((HERE/(name+".json")).read_bytes())


def load():
    cases,rows = [],{}
    for i in ("0","1"):
        cases.extend(read("inputs"+i)["instances"])
        for t in read("measurements"+i)["trials"]:
            rows[t["index"],t["arm"]] = t
    return cases,rows


def hit(t):
    return t["status"] in ANSWERS


def front(t):
    return hit(t) and t["engine"]=="front"


def score(t):
    return t["seconds"] if hit(t) else 120.0


def val(t):
    codes = {"TIMEOUT":"TO","CHECK_TIMEOUT":"CT","CHECK_OOM":"CM","UNKNOWN":"?"}
    if not hit(t):
        return codes.get(t["status"],t["status"])
    return ("**%.3f**" if front(t) else "%.3f")%t["seconds"]


def profile(cases,rows):
    result = []
    for i,c in enumerate(cases):
        ts = [rows[i,a] for a in ARMS]
        answers = {t["status"] for t in ts if hit(t)}
        if len(answers)>1 or (answers and c["result"]!="unknown" and c["result"].upper() not in answers):
            raise ValueError(f"status disagreement at {i}")
        result.append(dict(c, any=bool(answers), known=next(iter(answers),c["result"].upper()),
                           screen=any(map(front,ts)), wins=[t["arm"] for t in ts if hit(t)]))
    return result


# Descriptive groupings chosen after the trial. Preserve exact GBD labels below.
GROUPS = {
    "Verification and equivalence": (
        "algorithm-equivalence-checking", "equivalence-checking", "hardware-model-checking",
        "hardware-verification", "hashtable-safety", "miter", "multiplier-circuit-miters",
        "multiplier-verification", "risc-instruction-removal-golcrest", "software-verification"),
    "Scheduling and allocation": (
        "profitable-robust-production", "scheduling", "school-timetabling", "set-covering")
}


def groups(cases,rows):
    lines = ["", "## Exploratory groupings", "",
             "These two groups were chosen after scoring. Each counts distinct inputs. "
             "All TO means all three solvers timed out. The last three columns use "
             "archive labels on shared misses.", "",
             "| Labels | Inputs | Union | Shared misses | All TO | SAT | UNSAT | Unknown |",
             "|---|---:|---:|---:|---:|---:|---:|---:|"]
    for title,labels in GROUPS.items():
        subset=[c for c in profile(cases,rows) if c["family"] in labels]
        lost=[c for c in subset if not c["any"]]
        counts=Counter(c["result"] for c in lost)
        timeout=sum(all(rows[i,a]["status"]=="TIMEOUT" for a in ARMS)
                    for i,c in enumerate(cases) if c["family"] in labels)
        lines.append(f"| {title} | {len(subset)} | {len(subset)-len(lost)} | {len(lost)} | "
                     f' {timeout} | {counts["sat"]} | {counts["unsat"]} | {counts["unknown"]} |')
    for title,labels in GROUPS.items():
        lines.extend(["",title+" includes "+", ".join(f"`{label}`" for label in labels)+"."])
    return lines


def replays():
    return [t for shard in ("0","1") for t in read("memory"+shard)["trials"]]


def choice(c):
    return "kissat" if c["n"]>=5_000_000 or c["m"]>=30_000_000 else "cadical"


def secondary(cases,rows):
    ids = set(range(len(cases)))
    chosen = [rows[i,choice(c)] for i,c in enumerate(cases)]
    actual = {i for i,t in enumerate(chosen) if hit(t)}
    targets = sum(t["arm"]=="kissat" for t in chosen)
    lines = ["","## Size rule and memory replays","",
             "The [prespecified lookup](SECONDARY.md) selects Kissat for "
             f"{targets} inputs and CaDiCaL for {len(ids)-targets}. Using the measured 4 GB "
             f"outcomes would give {len(actual)} answers and {sum(map(score,chosen)):.2f} s PAR-2. "
             "These are projections without a new run or selection overhead.","",
             "| Compared with | Added | Lost | Net |","|---|---:|---:|---:|"]
    for a,name in zip(ARMS,NAMES):
        solved = {i for i in ids if hit(rows[i,a])}
        lines.append(f"| {name} | {len(actual-solved)} | {len(solved-actual)} | {len(actual)-len(solved):+d} |")
    trials = replays()
    rescued = {t["index"] for t in trials if hit(t)}
    unseen = {i for i in rescued if not any(hit(rows[i,a]) for a in ARMS)}
    outcomes=Counter(t["status"] for t in trials)
    recovery=(f"{sum(map(hit,trials))} trials verified answers on {len(rescued)} inputs, "
              f"including {len(unseen)} missed by all three arms at 4 GB." if rescued else
              f"No additional trial verified an answer. {outcomes['TIMEOUT']} timed out and "
              f"{outcomes['OOM']} ran out of memory again.")
    lines.extend(["",f"The separate 12 GB run repeated {len(trials)} memory kills on "
                  f'{len({t["index"] for t in trials})} inputs. {recovery} Only memory failures were repeated.',"",
                  "| Family | GBD | Backend | 4 GB | 12 GB result | Solve s | Peak GB |",
                  "|---|---|---|---|---|---:|---:|"])
    for t in sorted(trials,key=lambda t:(t["index"],t["arm"])):
        i,a=t["index"],t["arm"]
        value=f'{t["seconds"]:.3f}' if hit(t) else "-"
        prior=rows[i,a]["status"]
        lines.append(f'| {cases[i]["family"]} | {t["gbd"][:8]} | {a} | {prior} | {t["status"]} | '
                     f'{value} | {t["peak"]/1e9:.3f} |')
    return lines


def breakdown(cases,rows):
    lines = ["# Paired scores on 120 competition inputs","",
             "Each column uses Atlas with the indicated backend. Solve and check times are seconds. "
             "PAR-2 charges 120 s for each input without a verified answer. Check time sums "
             "successful checks only. Peak cgroup charge is in decimal GB.","",
             "| Backend | SAT | UNSAT | Total | Front | PAR-2 | Check | Peak | TO | OOM | CT | CM | Other |",
             "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for a,name in zip(ARMS,NAMES):
        ts = [rows[i,a] for i in range(len(cases))]
        c = Counter(t["status"] for t in ts)
        lines.append(f'| {name} | {c["SAT"]} | {c["UNSAT"]} | {sum(map(hit,ts))} | '
                     f'{sum(map(front,ts))} | {sum(map(score,ts)):.2f} | '
                     f'{sum(t["check_seconds"] for t in ts if hit(t)):.2f} | '
                     f'{max(t["peak"] for t in ts)/1e9:.3f} | {c["TIMEOUT"]} | {c["OOM"]} | '
                     f'{c["CHECK_TIMEOUT"]} | {c["CHECK_OOM"]} | '
                     f'{sum(v for k,v in c.items() if k not in ANSWERS|{"TIMEOUT","OOM","CHECK_TIMEOUT","CHECK_OOM"})} |')
    lines.extend(["","TO is a solve timeout. OOM is a solver memory kill. CT and CM are checker "
                  "timeouts and memory kills. Each failed check receives zero credit.","",
                  "| Left | Right | Both | Left only | Right only | Neither |",
                  "|---|---|---:|---:|---:|---:|"])
    wins = {a:{i for i in range(len(cases)) if hit(rows[i,a])} for a in ARMS}
    for l,r in combinations(ARMS,2):
        x,y = wins[l],wins[r]
        lines.append(f"| {l} | {r} | {len(x&y)} | {len(x-y)} | {len(y-x)} | {len(cases)-len(x|y)} |")
    lines.extend(["","| Backend | Verified by this arm alone | Missed |","|---|---:|---:|"])
    for a,name in zip(ARMS,NAMES):
        others = set.union(*(w for b,w in wins.items() if b!=a))
        lines.append(f"| {name} | {len(wins[a]-others)} | {len(cases)-len(wins[a])} |")
    union = set.union(*wins.values())
    lines.extend(["",f"The union has {len(union)} verified answers and leaves {len(cases)-len(union)} shared misses. "
                  "This is an oracle comparison. Each row has only one actual backend per trial.","",
                  "## Coverage by input slice","",
                  "The status split uses the original metadata, including cases with unknown status. "
                  "Prior means a GBD ID or isohash occurred in a listed earlier input lock.","",
                  "| Slice | Inputs | CaDiCaL | Kissat | AE | Union | Shared misses |",
                  "|---|---:|---:|---:|---:|---:|---:|"])
    for key in ("year","result","prior"):
        for value in sorted({c[key] for c in cases}):
            ix = {i for i,c in enumerate(cases) if c[key]==value}
            lines.append(f"| {key} {value} | {len(ix)} | "+" | ".join(str(len(ix&wins[a])) for a in ARMS)+
                         f" | {len(ix&union)} | {len(ix-union)} |")
    lines.extend(groups(cases,rows))
    lines.extend(["","## Families ranked by shared misses","",
                  "Cumulative share counts inputs missed by all three backends, once per input. "
                  "The three backend columns are verified solves. S, U and ? split shared misses "
                  "by their archived status. Families tied on misses are sorted alphabetically.","",
                  "| Family | Inputs | CaDiCaL | Kissat | AE | Shared misses | S | U | ? | Cumulative |",
                  "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|"])
    families = defaultdict(set)
    for i,c in enumerate(cases):
        families[c["family"]].add(i)
    total = 0
    for family,ix in sorted(families.items(),key=lambda kv:(-len(kv[1]-union),kv[0])):
        lost = ix-union
        total += len(lost)
        labels = Counter(cases[i]["result"] for i in lost)
        lines.append(f"| {family} | {len(ix)} | "+" | ".join(str(len(ix&wins[a])) for a in ARMS)+
                     f' | {len(lost)} | {labels["sat"]} | {labels["unsat"]} | {labels["unknown"]} | '
                     f'{100*total/max(1,len(cases)-len(union)):.1f}% |')
    lines.extend(secondary(cases,rows))
    lines.extend(["","## Individual results","",
                  "Bold times are verified structural decisions. The status shows the archived label, "
                  "with the verified answer appended for resolved unknowns. The main table uses "
                  "the frozen 4 GB budget only.","",
                  "| Year | Family | GBD | Status | CaDiCaL | Kissat | AE | Structural path |",
                  "|---|---|---|---|---:|---:|---:|---|"])
    for i,c in sorted(enumerate(profile(cases,rows)),key=lambda t:(t[1]["family"],t[1]["gbd"])):
        label=c["result"]
        if label=="unknown" and c["any"]:
            label+=" to "+c["known"]
        ts=[rows[i,a] for a in ARMS]
        routes=sorted({t["stages"][0]["stats"]["path"] for t in ts if front(t)})
        lines.append(f'| {c["year"]} | {c["family"]} | {c["gbd"][:8]} | {label} | '+
                     " | ".join(map(val,ts))+" | "+", ".join(routes)+" |")
    return "\n".join(lines)+"\n"


def chart_data(cases,rows):
    for i,c in enumerate(profile(cases,rows)):
        ts=[rows[i,a] for a in ARMS]
        paths={t["stages"][0]["stats"]["path"] for t in ts if front(t)}
        values=[("F " if front(t) else "")+val(t).strip("*") for t in ts]
        yield dict(year=c["year"],family=c["family"],gbd=c["gbd"],status=c["result"].upper(),
                   answer=c["known"],prior=int(c["prior"]),hits=list(map(hit,ts)),values=values,
                   path=", ".join(sorted(paths)) or "CDCL")


def chart(cases,rows):
    page=(HERE/"pareto.html").read_text(encoding="utf-8")
    marker='<script id="data" type="application/json">\n'
    start=page.index(marker)+len(marker)
    end=page.index("</script>",start)
    records=[json.dumps(c,separators=(",",":")).replace("<","\\u003c") for c in chart_data(cases,rows)]
    return page[:start]+"[\n"+",\n".join(records)+"\n]\n"+page[end:]


if __name__=="__main__":
    cases,rows=load()
    (HERE/"RESULTS.md").write_text(breakdown(cases,rows),encoding="utf-8",newline="\n")
    (HERE/"pareto.html").write_text(chart(cases,rows),encoding="utf-8",newline="\n")
