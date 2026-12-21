"""Sample the remaining main-track metadata without inspecting any formulas."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

from np.benchmarks.atlas33 import select_cases as previous

HERE = Path(__file__).resolve().parent
BROAD = previous.BROAD | {"vertex-cover"}
# Maximum per family after the unstratified draw, with no replacements.
FOCUS = {"relativized-pigeon-hole": 5, "vertex-cover": 3, "independent-set": 5,
         "maxsat-optimum": 4, "cardinality-constraints": 4, "perfect-matching": 4,
         "mutilated-chessboard": 4, "tseitin-formulas": 3}


# Limit software verification to the non-cryptographic workloads in scope.
OMIT = re.compile(r"pkcs|s2n|private.key|cipher|sha[0-9]|crypt|bitcoin|md5|aes|rsa[0-9]", re.I)


def prior():
    return previous.prior() + [previous.HERE / f"inputs{i}.json" for i in (0, 1)]


def retired():
    digests = {case["sha256"] for p in prior()
               for case in json.loads(p.read_bytes())["instances"]}
    return sorted(digests)


def rank(case):
    return sha256(("atlas31-heldout-v1/"+case["gbd"]).encode()).hexdigest()


def select(paths):
    data = {y: previous.panel.table(p, d) for (y, d), p in
            zip(previous.DIGESTS.items(), paths, strict=True)}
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
    eligible = sorted((r for r in pool.values() if r["family"] in BROAD
                       and not OMIT.search(r["filename"])), key=rank)
    broad = [dict(r, stratum="broad") for r in eligible[:32]]
    focus = []
    remaining = Counter(r["family"] for r in eligible[32:])
    for family, cap in FOCUS.items():
        matches = [r for r in eligible[32:] if r["family"] == family]
        focus.extend(dict(r, stratum="focus") for r in matches[:cap])
    rows = broad + sorted(focus, key=rank)
    if len({r["gbd"] for r in rows}) != len(rows):
        raise ValueError("GBD ID repeated")
    return dict(sources={previous.SOURCE+str(y): h for y, h in previous.DIGESTS.items()},
                excluded_locks=[p.relative_to(HERE.parent).as_posix() for p in prior()],
                eligible_broad=len(eligible), remaining={k: remaining[k] for k in FOCUS},
                instances=rows)


if __name__ == "__main__":
    for key, data in [("selection", select(map(Path, sys.argv[1:]))), ("retired", retired())]:
        with (HERE / f"{key}.json").open("x", newline="\n") as f:
            print(json.dumps(data, indent=2), file=f)
