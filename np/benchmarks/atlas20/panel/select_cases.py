"""Select the label-disjoint panel from archived metadata, without CNFs."""
from hashlib import sha256
import json
from pathlib import Path
import sys

from np.benchmarks.atlas13.long_panel import DIGESTS, SOURCE, panel

EARLY={
    2020:"1210a56e5638d3a2e942fdfeb3dfb68409032fb48d7f522e6aa04a6b0b4d72a8",
    2021:"071dd46f98d95e2408b71eea81070de9abdf29c177e2c20a6ce79434b116566a",
    2022:"40d5b9cdc38b781d2fc7c3a385bc199254771c0e01e2333537eb822601ef0fd8",
}
DIGESTS={**EARLY,**DIGESTS}
FAMILIES={"auto-correlation","cover","dining-philosophers","edit-distance",
          "minimal-superpermutation","perfect-matching","petrinet-concurrency",
          "relational-dependencies","rubikcube"}


def rank(x):
    return sha256(("atlas-bh-v1/"+x).encode()).hexdigest()


def select(paths):
    data={y:panel.table(p,d) for (y,d),p in zip(DIGESTS.items(),paths,strict=True)}
    excluded=[{r[i] for y in data if y not in EARLY for r in data[y]} for i in range(3)]
    groups={}
    for year in EARLY:
        for record in data[year]:
            g,h,f,_,result,*_,name,track=record
            if (f not in FAMILIES or result not in ("sat","unsat") or
                    any(record[i] in excluded[i] for i in range(3))):
                continue
            if len(g)!=32 or len(h)!=32 or f"main_{year}" not in track:
                raise ValueError(record)
            groups.setdefault(f,[]).append(dict(year=year,gbd=g,isohash=h,family=f,
                                                result=result,filename=name.split(",")[0]))
    rows=[]
    for f in sorted(FAMILIES):
        pool=sorted(groups[f],key=lambda r:rank(r["gbd"]))
        picked=set()
        for _ in range(2):
            candidates=[r for r in pool if r["gbd"] not in excluded[0] and r["isohash"] not in excluded[1]]
            if not candidates:
                break
            c=min(candidates,key=lambda r:r["result"] in picked)
            picked.add(c["result"])
            rows.append(c)
            excluded[0].add(c["gbd"])
            excluded[1].add(c["isohash"])
    if len(rows)!=17:
        raise ValueError("population changed")
    return dict(sources={SOURCE+str(y):v for y,v in DIGESTS.items()},
                excluded_labels="all 2023-26 Main labels and unclassified ssp-0",
                instances=rows)


if __name__=="__main__":
    print(json.dumps(select(map(Path,sys.argv[1:])),indent=2))
