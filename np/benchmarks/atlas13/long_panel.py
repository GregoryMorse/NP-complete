"""Plan the longer comparison from metadata only. Never fetch a CNF here."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

from np.benchmarks.atlas08 import panel
from np.benchmarks.atlas12.panel import EXCLUDE

HERE = Path(__file__).resolve().parent
DIGESTS = {
    2023: "9947072cb896b0a7c1142349e171cb599af13dfbd283f9eb0d4d4e6d36343be4",
    2024: "87f67b9b8276764db90f61330c1da4b31b70a4e7db9780a8a296ebdc9aef81ce",
    2025: panel.SNAPSHOT,
    2026: panel.CURRENT,
}
SOURCE = "https://benchmark-database.de/?context=cnf&track=main_"
ARMS = ["cadical", "kissat", "ae", "atlas121-cadical",
        "atlas13-cadical", "atlas13-kissat", "atlas13-ae"]


def select(paths):
    tables = {y:panel.table(p, digest) for (y,digest),p in zip(DIGESTS.items(),paths,strict=True)}
    known = tables[2025]+tables[2026]
    retired = [{row[i] for row in known} for i in range(3)]
    rows = []
    for year in (2023, 2024):
        for row in tables[year]:
            gbd, iso, family, _, result, *_, name, track = row
            if (any(row[i] in seen for i,seen in enumerate(retired)) or
                    family in EXCLUDE or result not in ("sat","unsat")):
                continue
            if (f"main_{year}" not in track or not family or
                    not all(re.fullmatch("[0-9a-f]{32}", key) for key in (gbd,iso))):
                raise ValueError("unexpected record")
            rows.append(dict(year=year,gbd=gbd,isohash=iso,family=family,
                             result=result,filename=name.split(",")[0]))
    rows.sort(key=lambda c:sha256(("atlas13-long-v1/"+c["gbd"]).encode()).hexdigest())
    if (len(rows)!=115 or len({r["gbd"] for r in rows})!=115 or
            len({r["isohash"] for r in rows})!=115 or
            len({r["family"] for r in rows})!=16 or
            Counter(r["result"] for r in rows)!=dict(sat=60,unsat=55)):
        raise ValueError("population changed")
    return dict(status="metadata only",sources={SOURCE+str(y):h for y,h in DIGESTS.items()},
                excluded=sorted(EXCLUDE),arms=ARMS,solve_seconds=300,check_seconds=600,
                job_bytes=12_000_000_000,seed=0,instances=rows)


if __name__=="__main__":
    print(json.dumps(select(map(Path,sys.argv[1:])), indent=2))
