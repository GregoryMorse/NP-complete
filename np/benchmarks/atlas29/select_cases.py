"""Two fixed samples from public metadata, before opening the formulas."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

from np.benchmarks.atlas26.select_cases import DIGESTS, SOURCE, panel, retired

HERE = Path(__file__).resolve().parent
RELEASE = "3bf1550ac416a5b2e8662cb0657edd77b671feb4"
CONTROL = "c6d5abd8868cfb6cc7520cd8ba356852abc2e6c6"
FOCUS = {"sliding-puzzle","minimal-superpermutation"}
BROAD = frozenset("""
2d-strip-packing antibandwidth argumentation baseball-lineup battleship
cardinality-constraints cellular-automata clique-width coloring coloring-clique
coloring-mycielski-graph cover diagnosis edge-matching edit-distance
equivalence-chain-principle fpga-routing generic-csp graceful-production
grandtour-puzzle graph-isomorphism gray_codes hamiltonian hamiltonian-cycle
hardware-bmc hardware-model-checking hardware-verification hgen hidoku
hypertree-decomposition independent-set independent-set-reconfiguration
influence-maximization knights-problem lam-discrete-geometry maximum-constraint-partition
maxsat-optimum mutilated-chessboard perfect-matching petrinet-concurrency
pigeon-hole planning puzzle quasigroup-completion random-csp random-graph-xorsat
random-modularity rbsat register-allocation relational-dependencies
relativized-pigeon-hole rooks scheduling school-timetabling set-covering
sgen social-golfer software-verification sorting-networks st-connectivity-principle
station-repacking stedman-triples subgraph-isomorphism subset-cardinality
subsumptiontest sudoku termination-analysis test-configuration tournament
tree-decomposition tseitin-formulas waerden
""".split())


def rank(row):
    return sha256(("atlas27-generalization-v1/"+row["gbd"]).encode()).hexdigest()


def locks():
    return retired()+[HERE.parent/"atlas26/inputs.json"]


def select(paths):
    data = {y:panel.table(p, d) for (y,d),p in zip(DIGESTS.items(),paths,strict=True)}
    excluded = {x for y in (2025,2026) for r in data[y] for x in r[:2]}
    for p in locks():
        excluded.update(re.findall("[0-9a-f]{32}",p.read_text(encoding="utf-8")))
    pool = {}
    for year in range(2020,2025):
        for g,h,f,_,result,*_,name,track in data[year]:
            if (excluded.intersection((g,h)) or f not in FOCUS|BROAD or
                    (result not in ("sat","unsat") and not (f in FOCUS and result=="unknown"))):
                continue
            if (f"main_{year}" not in track or
                    not all(re.fullmatch(r"[a-f0-9]{32}",key) for key in (g,h))):
                raise ValueError(g)
            pool.setdefault(g,dict(year=year,gbd=g,isohash=h,family=f,
                                   result=result,filename=name.split(",")[0]))
    seen = set()
    target,extra,wide = [],[],[]
    for row in sorted((x for x in pool.values() if x["family"] in FOCUS),
                      key=lambda x:(x["result"]!="unsat",x["result"]=="unknown",rank(x))):
        h = row["isohash"]
        if row["result"]=="unknown" or h in seen:
            extra.append(dict(row,stratum="diagnostic"))
        else:
            target.append(dict(row,stratum="focus"))
        seen.add(h)
    # First Main occurrence per GBD ID. Sample distinct isohashes by
    # taking the first 32 in salted ID order without status quotas.
    for row in sorted((x for x in pool.values() if x["family"] in BROAD),key=rank):
        if row["isohash"] not in seen:
            wide.append(dict(row,stratum="broad"))
            seen.add(row["isohash"])
    return dict(sources={SOURCE+str(y):h for y,h in DIGESTS.items()},
                excluded_locks=[p.relative_to(HERE.parent).as_posix() for p in locks()],
                eligible_broad=len(wide),instances=wide[:32]+sorted(target,key=rank)+sorted(extra,key=rank))


if __name__=="__main__":
    print(json.dumps(select(map(Path,sys.argv[1:])),indent=2))
