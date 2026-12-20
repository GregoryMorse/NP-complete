"""Draw two strata from metadata only, without consulting any solver times."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

from np.benchmarks.atlas20.panel.select_cases import DIGESTS, SOURCE, panel

HERE = Path(__file__).resolve().parent
# Family allowlist, one requested status per character. No security benchmarks.
STRATA = {
    "transfer": {
        "perfect-matching": "uuuu", "automata-synchronization": "u",
        "sliding-puzzle": "us", "minimal-superpermutation": "us",
        "petrinet-concurrency": "us", "coloring": "us",
        "school-timetabling": "s", "planning": "s", "fpga-routing": "s",
    },
    "controls": {
        "hardware-verification": "us", "software-verification": "us",
        "hardware-model-checking": "us", "scheduling": "us",
        "fixed-shape-random": "s", "random-csp": "s", "hgen": "s",
        "sgen-balanced": "u", "set-covering": "us", "argumentation": "us",
    },
}


def rank(g):
    return sha256(("atlas25-transfer-v1/"+g).encode()).hexdigest()


def retired():
    prior = HERE.parent
    return sorted(p for directory in (*[prior/f"atlas{i:02}" for i in range(4,26)],
                                      prior/"blind25")
                  for p in directory.rglob("*inputs*.json"))


def select(paths):
    data = {y:panel.table(p, d) for (y,d),p in zip(DIGESTS.items(), paths, strict=True)}
    locks = retired()
    excluded = {x for y in (2025, 2026) for r in data[y] for x in r[:2]}
    for p in locks:
        excluded.update(re.findall(r"[0-9a-f]{32}", p.read_text(encoding="utf-8")))
    pool = {}
    for year in range(2020, 2025):
        for g, h, family, _, result, *_, name, track in data[year]:
            if (excluded.intersection((g,h)) or result not in ("sat","unsat")
                    or not any(family in fs for fs in STRATA.values())):
                continue
            if (f"main_{year}" not in track or
                    not all(re.fullmatch(r"[a-f0-9]{32}", x) for x in (g,h))):
                raise ValueError(g)
            pool.setdefault(g, dict(year=year, gbd=g, isohash=h, family=family,
                                    result=result, filename=name.split(",")[0]))
    rows = []
    for stratum, families in STRATA.items():
        for family, slots in families.items():
            for slot in slots:
                c = min((x for x in pool.values() if x["family"] == family
                         and x["result"][0] == slot and x["isohash"] not in excluded
                         and x["gbd"] not in excluded), key=lambda x:rank(x["gbd"]))
                rows.append(dict(c, stratum=stratum))
                excluded.update((c["gbd"], c["isohash"]))
    return dict(sources={SOURCE+str(y):h for y,h in DIGESTS.items()},
                excluded_locks=[p.relative_to(HERE.parent).as_posix() for p in locks],
                instances=sorted(rows, key=lambda x:rank(x["gbd"])))


if __name__ == "__main__":
    print(json.dumps(select(map(Path, sys.argv[1:])), indent=2))
