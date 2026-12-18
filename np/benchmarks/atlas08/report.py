"""Generate the matched panel tables without solver binaries or downloaded inputs."""
from collections import Counter
import json
from statistics import median

from .panel import HERE
from .run import ENGINES

NAMES = dict(atlas="Atlas 0.8", cadical="CaDiCaL 3.1.0", kissat="Kissat 4.0.4", ae="AE-Kissat-MAB")


def records():
    return [r for s in (0,1) for r in json.loads((HERE/f"results{s}.json").read_bytes())["records"]]


def solved(r):
    return r["status"] in ("SAT","UNSAT")


def cell(r):
    if not solved(r):
        return r["status"].replace("TIMEOUT","TO")
    return f"{r['seconds']:.3f}"


def tables(rows):
    by = {e:{r["family"]:r for r in rows if r["engine"]==e} for e in ENGINES}
    atlas = by["atlas"]
    out = ["# Atlas 0.8 on held-out Main 2026 families", "",
           "One case per family label, one seed per engine. [Protocol and limitations](README.md). "
           "Time is in seconds. PAR-2 is the sum with a 120 s penalty for each unverified trial. "
           "Checking is separate. Peak is the largest job cgroup peak including file cache and checking.",
           "", "| Engine | Verified | SAT | UNSAT | Misses | PAR-2 ↓ | Check time | Peak GiB |",
           "|---|---:|---:|---:|---:|---:|---:|---:|"]
    for e,rs in by.items():
        cnt = Counter(r["status"] for r in rs.values())
        n = cnt["SAT"]+cnt["UNSAT"]
        par = sum(r["par2"] for r in rs.values())
        check = sum(r.get("check_s",0) for r in rs.values())
        peak = max(r["peak"] for r in rs.values())/2**30
        out.append(f"| {NAMES[e]} | {n}/{len(rs)} | {cnt['SAT']} | {cnt['UNSAT']} | {len(rs)-n} | "
                   f"{par:.2f} | {check:.2f} | {peak:.2f} |")
    union = {f for f in atlas if any(solved(by[e][f]) for e in ENGINES)}
    out.extend(["", f"The union of verified solves covers {len(union)}/{len(atlas)} cases. "
                "Win and loss count exclusive verified solves, independent of speed on shared solves.", "",
                "| Atlas vs | Win | Loss | Both | Neither |", "|---|---:|---:|---:|---:|"])
    for e in ENGINES[1:]:
        c = Counter((solved(atlas[f]), solved(by[e][f])) for f in atlas)
        out.append(f"| {NAMES[e]} | {c[True,False]} | {c[False,True]} | {c[True,True]} | {c[False,False]} |")
    out.extend(["", "## Atlas routing", "",
                "Stage times below add the structural pass and rewrite time, excluding CDCL and checking. "
                "A cap discards partial work and falls back on the input. A skip found no eligible plan.",
                "", "| Stage | Trials | Verified | Median ms | Max ms |", "|---|---:|---:|---:|---:|"])
    for stage in sorted({r.get("stage","error") for r in atlas.values()}):
        group = [r for r in atlas.values() if r.get("stage","error")==stage]
        ms = [1000*(r.get("rewrite_s",0)+r.get("front_s",0)) for r in group]
        out.append(f"| {stage} | {len(group)} | {sum(map(solved,group))} | {median(ms):.2f} | {max(ms):.2f} |")
    out.extend(["", "## Paired observations", "",
                "Numbers are verified solve times. TO means the solver reached the limit. "
                "CHECK_TO means a checker timed out. S and U denote SAT and UNSAT. "
                "The host column identifies the shard in the raw logs.",
                "", "| Family | Host | Class | Atlas | CaDiCaL | Kissat | AE | Atlas stage |",
                "|---|---:|:---:|---:|---:|---:|---:|---|"])
    for f in sorted(atlas):
        r = atlas[f]
        stage = r.get("stage","error")
        detail = r.get("limit") or (r.get("path") if stage=="front" else None)
        if detail:
            stage += " "+detail
        out.append(f"| {f} | {r['host']} | {r['result'][0].upper()} | "
                   + " | ".join(cell(by[e][f]) for e in ENGINES)+f" | {stage} |")
    return "\n".join(out)+"\n"


def render():
    meta = {}
    for i in (0,1):
        for r in json.loads((HERE/f"inputs{i}.json").read_bytes())["instances"]:
            meta[r["gbd"]] = dict(host=i,result=r["result"])
    return tables([dict(r,**meta[r["gbd"]]) for r in records()])


if __name__ == "__main__":
    (HERE/"RESULTS.md").write_text(render(),encoding="utf-8",newline="\n")
