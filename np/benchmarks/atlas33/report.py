"""Produce the public tables from frozen trial receipts. No solver required."""
from collections import Counter
from statistics import median

from np.benchmarks.atlas26.report import ENGINES, brief, pairs, summary, won
from .audit import ALL, ARMS, OFF, audit_replay, checked, extension, front, hit, read


def penalty(t, plan):
    return t["seconds"] if won(t) else plan["seconds"]*2


def screens(by, ids, version="30"):
    return [by[version+"-"+b, i] for i in ids for b in ENGINES]


def label(t):
    s = front(t)
    if not s:
        return "no stage"
    return s["stats"].get("path", s["status"]).replace("TIMEOUT", "cap")


def timing(trials, plan):
    n = Counter(t["status"] for t in trials)
    cost = sum(penalty(t, plan) for t in trials)
    check = sum(t["check_seconds"] for t in trials if won(t))
    peak = max(t["peak"] for t in trials)/1e9
    return (f"{n['SAT']} | {n['UNSAT']} | {sum(map(won,trials))} | "
            f"{cost:.2f} | {check:.2f} | {peak:.3f} | {n['TIMEOUT']} | "
            f"{n['CHECK_TIMEOUT']} | {n['OOM']} | {n['ERROR']+n['UNKNOWN']}")


def matched(cases, by, ids):
    yield "| Left | Right | Both | Left only | Right only | Neither | Added IDs | Lost IDs |"
    yield "|---|---|---:|---:|---:|---:|---|---|"
    for prefix in ("27-", ""):
        for engine in ENGINES:
            a, b = "30-"+engine, prefix+engine
            counts = pairs(by, a, b, ids)
            def only(x, y):
                return ", ".join(cases[i]["gbd"][:8] for i in ids
                                 if won(by[x, i]) and not won(by[y, i])) or "-"
            yield (f"| {a} | {b} | {counts[True,True]} | {counts[True,False]} | "
                   f"{counts[False,True]} | {counts[False,False]} | {only(a,b)} | {only(b,a)} |")


def ratio(n, d):
    return f"{n}/{d} ({100*n/d:.1f}%)" if d else "n/a"


def grants(by, ids, name):
    """Report only actual deadline extensions, even if a different backend later solved."""
    trials = screens(by, ids)
    observed = [t for t in trials if front(t)]
    given = [t for t in observed if extension(t) == name]
    false = [t for t in given if not hit(t)]
    active = {t["index"] for t in given}
    productive = {t["index"] for t in given if hit(t)}
    return dict(observed=len(observed), attempted=len(trials), given=given, false=false,
                active=active, never=active-productive, any_false={t["index"] for t in false},
                off_missed=productive-{i for i in ids if hit(by[OFF, i])})


def windows(cases, by, ids, plan):
    yield "### Conditional completion windows"
    yield ""
    yield ("A false grant is an actual 3.0 deadline extension without a verified frontend answer, "
           "even if a backend solved later. A marker on a fast answer is not a grant. "
           "Never productive means all grants of this type on that input failed. "
           "Excess sums the false grants' frontend time above the initial allowance.")
    yield ""
    yield "| Window | Logged / scheduled | Grants | False / logged | False / granted | Inputs granted | Any false | Never productive | False excess s |"
    yield "|---|---:|---:|---:|---:|---:|---:|---:|---:|"
    all_grants = []
    for name in ("binary", "support"):
        g = grants(by, ids, name)
        all_grants.extend(g["given"])
        f, n = len(g["false"]), len(g["given"])
        excess = sum(max(0, front(t)["seconds"]-plan["front_ms"]/1000) for t in g["false"])
        yield (f"| {name} | {g['observed']}/{g['attempted']} | {n} | "
               f"{ratio(f,g['observed'])} | {ratio(f,n)} | {len(g['active'])}/{len(ids)} | "
               f"{len(g['any_false'])} | {len(g['never'])} | {excess:.3f} |")
    if all_grants:
        yield ""
        yield ("Each case has three timed 3.0 screens and one frontend-only control "
               "with both new windows disabled. Times below are frontend milliseconds.")
        yield ""
        yield "| GBD | Family | Window | Grants | Verified on grants | Grant median | Off result | Off time |"
        yield "|---|---|---|---:|---:|---:|---|---:|"
        for i, name in sorted({(t["index"], extension(t)) for t in all_grants}):
            ts = [t for t in all_grants if t["index"] == i and extension(t) == name]
            on = median(front(t)["seconds"] for t in ts)*1000
            off = by[OFF, i]
            ms = f'{front(off)["seconds"]*1000:.2f}' if front(off) else "-"
            yield (f"| {cases[i]['gbd'][:8]} | {cases[i]['family']} | {name} | {len(ts)} | "
                   f"{sum(map(hit,ts))} | {on:.2f} | {off['status']} | {ms} |")


def misses(by, ids):
    yield "### Paired frontend misses"
    yield ""
    yield ("Shared misses reached UNKNOWN or timed out in both releases with the same "
           "backend. P95 uses nearest rank. Caps include conditional windows.")
    yield ""
    yield "| Arm | Trials | Median ms | P95 ms | Max ms | Caps |"
    yield "|---|---:|---:|---:|---:|---:|"
    for b in ENGINES:
        arms = ("27-"+b, "30-"+b)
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
    yield ("Counts are checked frontend hits across three backends per release. "
           "The off control runs once. Diagnostic reruns give both frontends "
           "15 seconds each and never change scores. Matching proof files are counted once.")
    yield ""
    yield "| GBD | Family | 2.7 hits | 3.0 hits | Off | 2.7 replay | 3.0 replay |"
    yield "|---|---|---:|---:|---|---|---|"
    for r in read(f"replay{shard}")["records"]:
        i = r["index"]
        counts = " | ".join(str(sum(map(hit, screens(by, [i], v)))) for v in ("27", "30"))
        def format_answer(x):
            if "path" not in x:
                return x["status"]
            if x["status"] == "SAT":
                return x["path"]+" SAT"
            if "strict" not in x:
                return x["path"]+" (same proof)"
            s = x["strict"]
            return f"{x['path']} ({s['rup']+s['rat']+s['pure']:,} additions)"
        yield (f"| {r['gbd'][:8]} | {cases[i]['family']} | {counts} | {by[OFF,i]['status']} | "
               f"{format_answer(r['27'])} | {format_answer(r['30'])} |")


def score(cases, plan, by):
    lines = ["# Atlas 3.0 held-out results", "",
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
        for arm in ARMS:
            lines.append(f"| {arm} | {timing([by[arm,i] for i in ids], plan)} |")
        lines += ["", *matched(cases, by, ids), "", *windows(cases, by, ids, plan),
                  "", *misses(by, ids), "", *structural(cases, by, shard), "",
                  "### Per-input results", "",
                  "| Family | GBD | Status | "+" | ".join(ARMS)+" | 2.7 screens | 3.0 screens |",
                  "|---|---|---|"+"---:|"*len(ARMS)+"---|---|"]
        for i in ids:
            c = cases[i]
            cells = " | ".join(brief(by[arm, i]) for arm in ARMS)
            lines.append(f"| {c['family']} | {c['gbd'][:8]} | {c['result']} | {cells} | "
                         f"{routes(by,i,'27')} | {routes(by,i,'30')} |")
        lines.append("")
    return "\n".join(lines)


if __name__ == "__main__":
    result = checked()
    audit_replay(*result)
    print(score(*result), end="")
