"""Recompute the retrospective tables from local receipts."""
import json
from pathlib import Path
from .inputs import cases, CIRCUITS, MULTIPLIERS, UNSAT

ROOT=Path(__file__).parent


def read(name):
    return json.loads((ROOT/(name+".json")).read_bytes())


def rows():
    return [t for j in ("0","1") for t in read("target"+j)["trials"]]


def table(columns, data):
    yield "| "+" | ".join(columns)+" |"
    yield "|---|"+"---:|"*(len(columns)-1)
    for row in data:
        yield "| "+" | ".join(map(str,row))+" |"
    yield ""


def target_summary():
    for seeds in ((0,), (1,), (0,1)):
        for arm in ("default","target2"):
            selected=[t for t in rows() if t["seed"] in seeds and t["arm"]==arm]
            hit=[t for t in selected if t["status"]=="UNSAT"]
            win={(t["index"],t["seed"]) for t in hit}
            if arm=="default":
                baseline=win
            yield [",".join(map(str,seeds)),arm,len(win),len(win-baseline),len(baseline-win),
                   sum(t["status"]=="TIMEOUT" for t in selected),sum(t["status"]=="OOM" for t in selected),
                   "%.2f"%(sum(t["seconds"] for t in hit)+120*(len(selected)-len(hit))),
                   "%.2f"%sum(t["check_seconds"] for t in hit)]


def options():
    yield "## CaDiCaL 3.1.0 on the 57 known UNSAT inputs"
    yield ""
    yield ("Wins and losses pair the same input and seed against default. PAR-2 counts "
           "120 seconds for failures. Independent replay time is separate.")
    yield ""
    yield from table(["Seeds","Mode","Verified","Wins","Losses","Timeout","OOM","PAR-2 s","Check s"],
                     target_summary())
    by={(t["index"],t["seed"],t["arm"]):t for t in rows()}
    yield "Per-trial cells give verified solve seconds, timeout (TO) or memory exhaustion (OOM)."
    yield ""
    def val(t):
        return "%.3f"%t["seconds"] if t["status"]=="UNSAT" else "TO" if t["status"]=="TIMEOUT" else t["status"]
    yield from table(["GBD","Family","Default 0","Target 2, seed 0","Default 1","Target 2, seed 1"],
            ([cases[i]["gbd"][:8],cases[i]["family"],
              *(val(by[i,s,a]) for s in (0,1) for a in ("default","target2"))]
             for i in sorted(UNSAT,key=lambda i:cases[i]["family"])))


def sweep():
    yield "## Wire projection"
    yield ""
    yield ("Each projection includes a timed CaDiCaL fallback. Setup includes discovery, "
           "proof output and rewriting. Later counts accepted merges after pass one. "
           "Split counts merges requiring a case split. Rows gives the backend clause count, "
           "including the original input on a skip.")
    yield ""
    replay={(t["index"],t["mode"]):t for t in read("checked")["records"]}
    timed={(t["index"],t["arm"]):t for t in read("compare")["trials"]}
    yield from table(["GBD","Mode","Setup ms","Merges","Structural","Split","Later","RUP steps","Rows","Fuel cap"],
              ([t["gbd"][:8],a,"%.2f"%(s["seconds"]*1000),s["merged"],s["structural"],s["local"],
                s["later"],s["steps"],s["output"] or cases[i]["m"],s["limit"]]
               for i in CIRCUITS+MULTIPLIERS for a in ("rup","full")
               for t in [timed[i,a]] for s in [t["projection"]]))
    yield "### Timed outcomes"
    yield ""
    yield "One seed, 60 seconds and 4 GB each. The two stock arms use unmodified binaries."
    yield ""
    arms=("cadical","kissat","rup","full")
    yield from table(["GBD",*arms],([cases[i]["gbd"][:8],*(timed[i,a]["status"] for a in arms)]
                                   for i in CIRCUITS+MULTIPLIERS))
    yield "### Separate instrumented Kissat run"
    yield ""
    yield ("Events count signed merges reported by each instrumented pass. Overlap counts "
           "the full prototype's links implied by the signed transitive closure of those events. "
           "The two overlap columns can intersect. Joint closure can also connect through both passes.")
    yield ""
    yield from table(["GBD","Sweep events","Congruence events","Full links","Sweep overlap",
                      "Congruence overlap","Joint overlap","Outside joint"],
          ([r["gbd"][:8],t["sweep"],t["congruence"],r["stats"]["merged"],r["sweep"],
            r["congruence"],r["either"],r["stats"]["merged"]-r["either"]]
           for t in read("observed")["records"] for r in [replay[t["index"],"full"]]))
    yield "## Column normalization"
    yield ""
    yield ("HA and FA count verified signed pairs, one per sum output and arity. "
           "Links count adjacent cells classified by the number of input bits in their joint column. "
           "RAT and RUP refer to prefix replay on the original instance.")
    yield ""
    yield from table(["GBD","HA","FA","3 bits","4 bits","5 bits","Bit identities","RAT","RUP","Prefix bytes"],
        ([r["gbd"][:8],r["half"],r["full"],*(r["linked"][str(k)] for k in (3,4,5)),
          r["equivalences"],r["checked"]["rat"],r["checked"]["rup"],r["bytes"]]
         for r in read("columns")["records"]))
    yield ("Both separate disagreement challenges verified. Below are the original problem trials, "
           "including construction and any proof joining in the solve budget.")
    yield ""
    yield from table(["GBD","Mode","Setup s","Added clauses","Common reference groups","Result"],
        ([r["gbd"][:8],r["arm"],"%.3f"%r["setup"],r["exported"],r["collision_groups"],r["status"]]
         for r in read("extend")["trials"]))


def render():
    return "\n".join(["# Study 45 results","",
       "See [interpretation and reproduction](README.md). All inputs come from [study 43](../atlas43/RESULTS.md).",
       "",*sweep(),*options()]).rstrip()+"\n"


if __name__=="__main__":
    (ROOT/"RESULTS.md").write_bytes(render().encode())
