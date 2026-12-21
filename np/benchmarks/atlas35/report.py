"""Print paired scores, attribution and single-instance times from verified receipts."""
from collections import Counter
from statistics import median

from np.benchmarks.atlas26.report import brief, pairs, summary, won
from np.benchmarks.atlas33.audit import front, hit
from np.benchmarks.atlas33.report import label, timing
from .audit import PANEL, checked, read


def screens(by, ids, version):
    return [by[version+"-"+b, i] for i in ids for b in PANEL.engines]


def differences(cases, by, ids):
    yield "| Left | Right | Both | Left only | Right only | Neither | Added IDs | Lost IDs |"
    yield "|---|---|---:|---:|---:|---:|---|---|"
    for prefix in (PANEL.old+"-", ""):
        for engine in PANEL.engines:
            a, b = PANEL.new+"-"+engine, prefix+engine
            counts = pairs(by, a, b, ids)

            def only(x, y):
                return ", ".join(cases[i]["gbd"][:8] for i in ids
                                 if won(by[x, i]) and not won(by[y, i])) or "-"

            yield (f"| {a} | {b} | {counts[True,True]} | {counts[True,False]} | "
                   f"{counts[False,True]} | {counts[False,False]} | {only(a,b)} | {only(b,a)} |")


def windows(by, ids, plan):
    yield "### Conditional deadlines"
    yield ""
    yield ("False means a deadline was extended without a verified frontend answer. "
           "Excess sums the time above the initial allowance on those attempts. "
           "Each release screens each input once per backend. A marker alone does not count.")
    yield ""
    yield "| Release | Window | Logged | Grants | False | False / logged | False / grants | Inputs granted | Inputs with any false | False excess s |"
    yield "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|"

    def pct(n, d):
        return f"{100*n/d:.1f}%" if d else "n/a"

    for v in (PANEL.old, PANEL.new):
        observed = [t for t in screens(by, ids, v) if front(t)]
        for name in ("binary", "support", "planning"):
            given = [t for t in observed if PANEL.extension(t) == name]
            failed = [t for t in given if not hit(t)]
            a, b = len(failed), len(given)
            excess = sum(max(0, front(t)["seconds"]-plan["front_ms"]/1000) for t in failed)
            yield (f"| {v} | {name} | {len(observed)} | {b} | {a} | {pct(a,len(observed))} | "
                   f"{pct(a,b)} | {len({t['index'] for t in given})} | "
                   f"{len({t['index'] for t in failed})} | {excess:.3f} |")


def misses(by, ids):
    yield "### Shared frontend misses"
    yield ""
    yield "Both releases returned UNKNOWN or reached a deadline with the same backend. P95 uses nearest rank."
    yield ""
    yield "| Arm | Trials | Median ms | P95 ms | Max ms | Timeouts |"
    yield "|---|---:|---:|---:|---:|---:|"
    for b in PANEL.engines:
        arms = (PANEL.old+"-"+b, PANEL.new+"-"+b)
        shared = [i for i in ids if all(front(by[a, i]) and
                  front(by[a, i])["status"] in ("UNKNOWN", "TIMEOUT") for a in arms)]
        for a in arms:
            stages = [front(by[a, i]) for i in shared]
            times = summary(s["seconds"]*1000 for s in stages)
            stats = " | ".join(f"{x:.2f}" for x in times) if times else "- | - | -"
            yield f"| {a} | {len(shared)} | {stats} | {sum(s['status']=='TIMEOUT' for s in stages)} |"


def routes(by, i, version):
    labels = Counter(label(t) for t in screens(by, [i], version))
    return ", ".join(f"{name} ({n})" for name, n in sorted(labels.items()))


def structural(cases, by, shard):
    yield "### Frontend attribution"
    yield ""
    yield ("Hits are checked frontend decisions across three backends. "
           "New time is the median successful 3.1 frontend time in ms. "
           "Off disables the binary and support extensions for a separate frontend control. "
           "Direct replays have a 15 s budget. Duplicate proofs are checked once in Python.")
    yield ""
    yield "| GBD | Family | 3.0 hits | 3.1 hits | New time | Off | 3.1 replay | 3.0 replay |"
    yield "|---|---|---:|---:|---:|---|---|---|"
    for r in read(f"replay{shard}")["records"]:
        i = r["index"]
        counts = " | ".join(str(sum(map(hit, screens(by, [i], v)))) for v in (PANEL.old, PANEL.new))
        times = [1000*front(t)["seconds"] for t in screens(by, [i], PANEL.new) if hit(t)]
        ms = f"{median(times):.2f}" if times else "-"

        def answer(x):
            if "path" not in x:
                return x["status"]
            if x["status"] == "SAT":
                return x["path"]+" SAT"
            if "strict" not in x:
                return x["path"]+" (same proof)"
            s = x["strict"]
            return f"{x['path']} ({s['rup']+s['rat']+s['pure']:,} additions)"

        yield (f"| {r['gbd'][:8]} | {cases[i]['family']} | {counts} | {ms} | "
               f"{by[PANEL.off,i]['status']} | {answer(r[PANEL.new])} | {answer(r[PANEL.old])} |")


def score(cases, plan, by):
    lines = ["# Atlas 3.1 held-out results", "",
             "One seed. Each timeout or unverified answer costs 120 seconds in summed PAR-2. "
             "Solve times include screening and proof output. Check times sum successful checks only. "
             "Peak is the maximum trial cgroup charge in decimal GB. "
             "TO means solve timeout, CT checker timeout and OOM a memory kill anywhere in the trial.",
             "", "Per-input times are seconds. **Bold** denotes a verified frontend result. "
             "The status column is the archived label. The off control is excluded from all scores.", ""]
    for shard, ids in enumerate(plan["shards"]):
        group = cases[ids[0]]["stratum"]
        lines += [f"## {group.capitalize()} ({len(ids)})", "",
                  "| Arm | SAT | UNSAT | Solved | PAR-2 s | Check s | Peak GB | TO | CT | OOM | Other |",
                  "|---|"+"---:|"*10]
        for arm in PANEL.arms:
            lines.append(f"| {arm} | {timing([by[arm,i] for i in ids], plan)} |")
        lines += ["", *differences(cases, by, ids), "", *windows(by, ids, plan),
                  "", *misses(by, ids), "", *structural(cases, by, shard), "",
                  "### Per-input results", "",
                  "| Family | GBD | Status | "+" | ".join(PANEL.arms)+" | 3.0 screens | 3.1 screens |",
                  "|---|---|---|"+"---:|"*len(PANEL.arms)+"---|---|"]
        for i in ids:
            c = cases[i]
            cells = " | ".join(brief(by[arm, i]) for arm in PANEL.arms)
            lines.append(f"| {c['family']} | {c['gbd'][:8]} | {c['result']} | {cells} | "
                         f"{routes(by,i,PANEL.old)} | {routes(by,i,PANEL.new)} |")
        lines.append("")
    return "\n".join(lines)


if __name__ == "__main__":
    print(score(*checked()), end="")
