"""Reproduce the scored ablation, follow-ups and uncapped phase timings."""
from collections import Counter
import json
from pathlib import Path
from statistics import median

HERE=Path(__file__).resolve().parent
LABELS={
    "cadical":"CaDiCaL 3.1.0", "factor":"CaDiCaL factor, original adapter",
    "auto-c":"0.8 + CaDiCaL", "auto-k":"0.8 + Kissat 4.0.4", "auto-a":"0.8 + AE-Kissat-MAB",
    "atlas09":"0.9 + AE-Kissat-MAB", "factor-fixed":"CaDiCaL factor, corrected adapter",
}


def read(name):
    return json.loads((HERE/name).read_bytes())


def rows():
    return [r for phase in ("compare","pilot","repeat") for i in range(2)
            for r in read(f"{phase}{i}.json")["records"]]


def value(r):
    if r["status"] in ("SAT","UNSAT"):
        return f"{r['seconds']:.3f}"
    return "TO" if r["status"]=="TIMEOUT" else r["status"]


def render():
    data=rows()
    by={e:{r["family"]:r for r in data if r["engine"]==e} for e in LABELS}
    out=["# Atlas 0.9 regression results", "",
         "All 44 inputs were already retired. [Method, versions and limitations](README.md). "
         "Each miss costs 120 seconds. Checker time is additional. "
         "The last two rows are separate follow-ups. The first factor row retains its two errors.",
         "", "| Configuration | SAT | UNSAT | Verified | TO | Errors | PAR-2 sum (s) | Checks (s) | Peak GiB |",
         "|---|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for engine,label in LABELS.items():
        group=by[engine].values()
        c=Counter(r["status"] for r in group)
        par=sum(r["par2"] for r in group)
        checks=sum(r.get("check_s",0) for r in group)
        peak=max(r["peak"] for r in group)/2**30
        out.append(f"| {label} | {c['SAT']} | {c['UNSAT']} | {c['SAT']+c['UNSAT']}/44 | "
                   f"{c['TIMEOUT']} | {c['ERROR']} | {par:.2f} | {checks:.2f} | {peak:.2f} |")
    out.extend(["","The check-time column omits failed checks without a recorded duration. "
                "Peak memory is the maximum job cgroup peak including file cache and checking.",
                "", "## Matched cases", "",
                "Times are seconds through proof assembly or model production. "
                "F and F+ denote the original and corrected factor adapters. C, K and A denote "
                "CaDiCaL, Kissat and AE. Size skips precede block discovery. TO denotes solver timeout.",
                "", "| Family | C | F | 0.8 C | 0.8 K | 0.8 A | 0.9 A | F+ | 0.9 route |",
                "|---|---:|---:|---:|---:|---:|---:|---:|---|"])
    for family in sorted(by["atlas09"]):
        r=by["atlas09"][family]
        path=r["path"] if r["stage"]=="front" else r["stage"]
        out.append("| "+family+" | "+" | ".join(value(by[e][family]) for e in LABELS)+" | "+path+" |")
    out.extend(["","## Where the old 90 ms screen spent time","",
                "Median milliseconds over three separate instrumented 0.8 runs. "
                "The first column measures input parsing and materialisation. "
                "A dash indicates a phase without an end marker. The large-input "
                "literal check can return partway through indexing. These timings exclude "
                "process launch, plan verification, emission and teardown. "
                "Graph colouring is a non-capped control.",
                "", "| Family | Load | Index | Refine | Incidence | Initial search | Slice search |",
                "|---|---:|---:|---:|---:|---:|---:|"])
    for item in sorted(read("timing0.json")+read("timing1.json"),key=lambda x:x["family"]):
        cells=[]
        for key in ("trace","index","refine","incident","initial","slices"):
            vals=[r[key] for r in item["us"] if key in r]
            cells.append(f"{median(vals)/1000:.2f}" if vals else "–")
        out.append("| "+item["family"]+" | "+" | ".join(cells)+" |")
    return "\n".join(out)+"\n"


if __name__=="__main__":
    (HERE/"RESULTS.md").write_text(render(),encoding="utf-8",newline="\n")
