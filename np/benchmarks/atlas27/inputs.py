"""Restore only the ten retired Main inputs under study and one positive control."""
from pathlib import Path
import json
from np.benchmarks.atlas08.panel import cnf, get

HERE = Path(__file__).resolve().parent
GATES = ("a552a058", "6a3e3d3a", "889b6d29", "02f6ca52", "5ff92b9f")
CHOICES = ("3dbec93f", "ceed053b", "97f2d368", "eb8a25e0", "bd3f31c8")
CONTROL = "53d23b2b"


def cases():
    sources = [HERE.parent / name for name in ("atlas26/inputs.json", "atlas08/inputs1.json")]
    data = {x["gbd"][:8]:x for p in sources for x in json.loads(p.read_bytes())["instances"]}
    return {key:data[key] for key in GATES + CHOICES + (CONTROL,)}


if __name__ == "__main__":
    for key, row in cases().items():
        fetched = get({"gbd":row["gbd"]})
        for field in ("sha256","xz_sha256","m","n"):
            if row[field] != fetched[field]:
                raise ValueError(f"{key} {field} changed")
        target = Path("cases")
        target.mkdir(exist_ok=True)
        dst = target / (key+".cnf")
        if not dst.exists():
            dst.symlink_to(cnf(row["gbd"]).resolve())
