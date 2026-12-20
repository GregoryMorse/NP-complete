"""Two fixed draws from SAT Competition metadata, with no view of CNF content."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

from np.benchmarks.atlas29.select_cases import BROAD, DIGESTS, HERE as OLD, SOURCE, locks, panel

HERE = Path(__file__).parent
FOCUS = {"fpga-routing": (1, 2), "graph-isomorphism": (2, 6),
         "relativized-pigeon-hole": (0, 5), "tseitin-formulas": (0, 6)}


def prior():
    return locks() + [OLD / f"inputs{i}.json" for i in (0, 1)]


def retired():
    digests = set(json.loads((OLD / "retired.json").read_bytes()))
    for i in (0, 1):
        inputs = json.loads((OLD / f"inputs{i}.json").read_bytes())
        digests.update(r["sha256"] for r in inputs["instances"])
    return sorted(digests)


def rank(row):
    return sha256(("atlas30-heldout-v1/" + row["gbd"]).encode()).hexdigest()


def select(paths):
    data = {y: panel.table(p, d) for (y, d), p in zip(DIGESTS.items(), paths, strict=True)}
    excluded = {x for y in (2025, 2026) for r in data[y] for x in r[:2]}
    for path in prior():
        excluded.update(re.findall("[0-9a-f]{32}", path.read_text(encoding="utf-8")))
    pool = {}
    for year in range(2020, 2025):
        for g, h, family, _, result, *_, name, track in data[year]:
            if excluded.intersection((g, h)) or result not in ("sat", "unsat"):
                continue
            if (f"main_{year}" not in track or
                    not all(re.fullmatch("[0-9a-f]{32}", x) for x in (g, h))):
                raise ValueError(g)
            pool.setdefault(h, dict(year=year, gbd=g, isohash=h, family=family,
                                    result=result, filename=name.split(",")[0]))
    eligible = sorted((r for r in pool.values() if r["family"] in BROAD), key=rank)
    broad = [dict(r, stratum="broad") for r in eligible[:32]]
    focus = []
    for family, quotas in FOCUS.items():
        for status, quota in zip(("sat", "unsat"), quotas, strict=True):
            matches = [r for r in eligible[32:] if r["family"] == family and r["result"] == status]
            if len(matches) < quota:
                raise ValueError((family, status))
            focus.extend(dict(r, stratum="focus") for r in matches[:quota])
    rows = broad + sorted(focus, key=rank)
    if len({r["gbd"] for r in rows}) != len(rows):
        raise ValueError("GBD ID repeated")
    return dict(sources={SOURCE+str(y): h for y, h in DIGESTS.items()},
                excluded_locks=[p.relative_to(OLD.parent).as_posix() for p in prior()],
                eligible_broad=len(eligible), instances=rows)


if __name__ == "__main__":
    for key, data in [("selection", select(map(Path, sys.argv[1:]))), ("retired", retired())]:
        with (HERE / f"{key}.json").open("x", newline="\n") as f:
            print(json.dumps(data, indent=2), file=f)
