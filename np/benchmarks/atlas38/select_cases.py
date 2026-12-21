"""All independent-set isohashes left in the frozen 3.1 metadata pool."""
import json
from pathlib import Path
import sys
from unittest.mock import patch

from np.benchmarks.atlas35 import select_cases as base

HERE = Path(__file__).resolve().parent


def select(paths):
    old = json.loads((base.HERE / "selection.json").read_bytes())
    if base.select(paths) != old:
        raise ValueError("the archived 3.1 selection must reproduce exactly")
    with patch.object(base, "FOCUS", {"independent-set": old["remaining"]["independent-set"]}):
        rows = base.select(paths)["instances"]
    excluded = {x[k] for x in old["instances"] for k in ("gbd", "isohash")}
    new = [r for r in rows if r["stratum"] == "focus"
           and not excluded.intersection((r["gbd"], r["isohash"]))]
    if len(new) != 4 or len({r["gbd"] for r in new}) != 4:
        raise ValueError("remaining family population changed")
    return dict(parent="atlas35/selection.json", sources=old["sources"], instances=new)


if __name__ == "__main__":
    with (HERE / "selection.json").open("x", newline="\n") as f:
        print(json.dumps(select(list(map(Path, sys.argv[1:]))), indent=2), file=f)
