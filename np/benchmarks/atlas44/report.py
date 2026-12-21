"""Generate all tables from the checked measurements without access to CNF caches."""
from collections import Counter
import json
from pathlib import Path
from statistics import median

from .inputs import cases

ROOT = Path(__file__).parent


def read(name):
    return json.loads((ROOT / (name+".json")).read_bytes())


def table(columns, rows):
    yield "| " + " | ".join(columns) + " |"
    yield "|---|" + "---:|" * (len(columns)-1)
    for row in rows:
        yield "| " + " | ".join(map(str, row)) + " |"
    yield ""


def ratio(a, b):
    return f"{a}/{b}" if b else "-"


def probe_counts(row, balanced, hints=None):
    ids = [i for i,t in enumerate(row["probes"]) if t["balanced"] == balanced]
    if hints is None:
        return ratio(sum(row["probes"][i]["result"]=="identity" for i in ids), len(ids))
    return ratio(sum(all(hints[i]) for i in ids), len(ids))


def census():
    records = sorted(read("study")["records"], key=lambda r: (r["solved"], r["family"], r["gbd"]))
    yield "## Verification and equivalence"
    yield ""
    yield ("The first 11 had three timeouts in study 43. The last four had at least one "
           "verified solution. Status comes from that audit. Free inputs include undriven wires "
           "and feedback cuts. Times cover census and probe construction, excluding SAT calls.")
    yield ""
    yield from table(["GBD","Family","Control","Status","Free","AND","MUX","MAJ","XOR",
                      "Depth","Feedback","ms"],
                     ([r["gbd"][:8],r["family"],"yes" if r["solved"] else "-",cases[r["index"]]["known"],
                       r["free"],r["and"],r["mux"],r["maj"],r["xor"],r["depth"],r["feedback"],
                       round(1000*r["seconds"],1)] for r in records))
    yield "### Simulation"
    yield ""
    yield ("Count nonconstant signature classes up to complementation. Repeat counts wires "
           "in nonsingleton classes. Max is the largest such class. Extra counts candidate "
           "links after structural grouping. Balanced is a subset of Extra. Constants are separate. "
           "The full size histograms are in [study.json](study.json).")
    yield ""
    for width in (256,512):
        yield f"#### {width} patterns"
        yield ""
        yield from table(["GBD","Outputs","Structural duplicates","Constants","Classes","Singletons",
                          "Repeat","Max","Extra","Balanced"],
                         ([r["gbd"][:8],r["active"]-r["free"],r["structural"],s["constants"],s["classes"],
                           s["singletons"],s["repeated_wires"],s["largest"],s["beyond_structure"],
                           s["balanced_beyond"]] for r in records for s in [r[f"sim{width}"]]))
    yield "### Candidate checks"
    yield ""
    yield ("Local counts are LRAT-verified identities / probes in six-level cones. "
           "Original counts are pairs with both implications replayed by unit propagation "
           "on the raw formula / probes, including local differences. A dash means no probes "
           "in a stratum. The original check was limited to three million clauses.")
    yield ""
    orig = {r["gbd"]:r["hints"] for r in read("original")["records"]}
    yield from table(["GBD","Local balanced","Local skew","Original balanced","Original skew"],
                     ([r["gbd"][:8],probe_counts(r,True),probe_counts(r,False),
                       *([probe_counts(r,b,orig[r["gbd"]]) for b in (True,False)]
                         if r["gbd"] in orig else ["-","-"])] for r in records))
    yield "### Arithmetic cuts"
    yield ""
    yield ("Pairs count distinct sum and carry outputs per shared support. Coverage counts "
           "distinct paired sum outputs / all sum outputs. Cuts may overlap. Caps counts "
           "outputs where the cut search reached its limit.")
    yield ""
    yield from table(["GBD","HA pairs","HA supports","2-input coverage","FA pairs","FA supports",
                      "3-input coverage","Caps","MAJ skips"],
                     ([r["gbd"][:8],r["pairs2"],r["supports2"],ratio(r["paired2"],r["xor2"]),
                       r["pairs3"],r["supports3"],ratio(r["paired3"],r["xor3"]),r["cut_caps"],
                       r["maj_skips"]] for r in records))


def trials(kind):
    return [t for shard in ("0","1") for t in read(kind+shard)["trials"]]


def summary(kind):
    ts = trials(kind)
    baseline = {(t["index"],t["seed"]) for t in ts if t["arm"]=="default" and t["status"]=="SAT"}
    for a in read(kind+"0")["arms"]:
        arm = [t for t in ts if t["arm"]==a]
        wins = {(t["index"],t["seed"]) for t in arm if t["status"]=="SAT"}
        count = Counter(t["status"] for t in arm)
        cost = sum(t["seconds"] if t["status"]=="SAT" else 120 for t in arm)
        yield [a,len(wins),len(wins-baseline),len(baseline-wins),count["TIMEOUT"],count["OOM"],
               f"{cost:.2f}",f"{sum(t['check_s'] or 0 for t in arm):.2f}"]


def search(kind, title):
    yield "## " + title
    yield ""
    yield ("Each verified model counts once per input and seed. Wins and losses are paired "
           "against default. PAR-2 charges 120 s for either failure. Checking is separate. "
           "The two samples have different selection rules and seed counts.")
    yield ""
    yield from table(["CaDiCaL","SAT","Wins","Losses","Timeout","OOM","PAR-2 s","Check s"],summary(kind))
    yield ("Each cell lists results by ascending seed. **S** means verified SAT, "
           "**T** timeout and **M** memory limit.")
    yield ""
    arms = list(read(kind+"0")["arms"])
    data = {(t["index"],t["arm"],t["seed"]):t["status"][0] for t in trials(kind)}
    seeds = sorted({s for i,a,s in data})
    ids = sorted({i for i,a,s in data},key=lambda i:(cases[i]["family"],cases[i]["gbd"]))
    yield from table(["GBD","Family",*arms],
                     ([cases[i]["gbd"][:8], cases[i]["family"],
                       *["".join(data[i,a,s] for s in seeds).replace("O","M") for a in arms]]
                      for i in ids))


def common_seeds():
    data = [t for k in ("phase","control") for t in trials(k)
            if t["seed"] in (0,1) and t["arm"] in ("default","target2")]
    for seeds in ((0,), (1,), (0,1)):
        baseline = set()
        for arm in ("default","target2"):
            rows = [t for t in data if t["seed"] in seeds and t["arm"]==arm]
            solved = {(t["index"],t["seed"]) for t in rows if t["status"]=="SAT"}
            cost = sum(t["seconds"] if t["status"]=="SAT" else 120 for t in rows)
            if arm=="default":
                baseline = solved
            yield [",".join(map(str,seeds)),arm,len(rows),len(solved),len(solved-baseline),
                   len(baseline-solved),len({i for i,s in solved}),f"{cost:.2f}"]


def render():
    lines = ["# Atlas 3.6 development measurements","",
             "Retrospective samples from [study 43](../atlas43/RESULTS.md). "
             "See [methods and limits](README.md) for the selection rules.","",*census(),
             "## Restored Hall",""]
    ts = read("hall")["trials"]
    solve,check = (median(1000*t[k] for t in ts) for k in ("seconds","check_seconds"))
    lines.append(f"Median solve {solve:.2f} ms, median LRAT replay {check:.2f} ms.")
    lines.append("")
    lines.extend(table(["GBD","Solve ms","Check ms","RUP","RAT","Pure","Bytes"],
                       ([read("hall")["gbd"][:8],round(t["seconds"]*1000,3),
                         round(t["check_seconds"]*1000,3),t["strict"]["rup"],t["strict"]["rat"],
                         t["strict"]["pure"],t["trace_bytes"]] for t in ts)))
    lines.extend(search("phase","SAT backend disagreements, 15 inputs and three seeds"))
    lines.extend(search("control","Follow-up on 35 other SAT inputs and two seeds"))
    lines.extend(["## Common seeds across all 50 SAT inputs","",
                  "These rows reuse the two experiments above. Distinct counts a formula once "
                  "if either seed solved it. Target 2 was selected after the first experiment.",""])
    lines.extend(table(["Seeds","Arm","Trials","SAT","Wins","Losses","Distinct","PAR-2 s"], common_seeds()))
    return "\n".join(lines).rstrip()+"\n"


if __name__=="__main__":
    (ROOT/"RESULTS.md").write_bytes(render().encode())
