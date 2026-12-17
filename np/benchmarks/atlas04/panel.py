"""Metadata-only selection. Do not fetch any CNF until after the freeze."""
from collections import Counter, defaultdict
from hashlib import sha256
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import sys
import time

from np.benchmarks.blind25.data import fetch
from np.native_sat.build import sha

HERE = Path(__file__).parent
PANEL = HERE/"selection.json"
SNAPSHOT = "6c3c9d90500f3e75b8965096dffedd625ac2ab4eb41bdc29f4a2d0d4530b7a51"


class Table(HTMLParser):
    def __init__(self):
        super().__init__()
        self.rows, self.cells, self.cell = [], [], None

    def handle_starttag(self, tag, attrs):
        if tag == "tr":
            self.cells = []
        elif tag == "td":
            self.cell = []

    def handle_data(self, data):
        if self.cell is not None:
            self.cell.append(data)

    def handle_endtag(self, tag):
        if tag == "td" and self.cell is not None:
            self.cells.append("".join(self.cell).strip())
            self.cell = None
        elif tag == "tr" and len(self.cells) == 10:
            self.rows.append(self.cells)


def rank(item):
    return sha256(("atlas04-main25-v1/"+item).encode()).hexdigest()


def select(snapshot):
    if sha(snapshot) != SNAPSHOT:
        raise ValueError("use the archived Main 2025 metadata snapshot")
    table = Table()
    table.feed(snapshot.read_text(encoding="utf-8"))
    archive = json.loads((HERE.parents[1]/"research/neon/support_census.json").read_bytes())
    retired = {r["gbd"] for r in archive["records"]}
    old = {r["family"] for r in archive["records"]}
    iso = {r[1] for r in table.rows if r[0] in retired}
    if len(table.rows) != 400 or len(retired) != 52 or len(old) != 32:
        raise ValueError("unexpected population")
    pool = defaultdict(list)
    for gbd, isohash, family, author, label, *_, name, track in table.rows:
        if family in old or gbd in retired or isohash in iso or label not in ("sat", "unsat"):
            continue
        if not re.fullmatch("[0-9a-f]{32}", gbd) or "main_2025" not in track:
            raise ValueError("bad metadata")
        pool[family].append(dict(gbd=gbd, isohash=isohash, family=family,
                                 result=label, filename=name.split(",")[0]))
    # Prefer single-label families so flexible families can balance the quotas.
    order = sorted(pool, key=lambda f: (len({x["result"] for x in pool[f]}), rank(f)))
    need = Counter(sat=30, unsat=30)
    picked = []
    for family in order:
        eligible = [r for r in pool[family] if need[r["result"]] and r["isohash"] not in iso]
        if eligible:
            r = min(eligible, key=lambda x: (-need[x["result"]], rank(x["gbd"])))
            picked.append(r)
            need[r["result"]] -= 1
            iso.add(r["isohash"])
    if sum(need.values()):
        raise ValueError("could not fill quotas")
    return dict(snapshot=SNAPSHOT, track="main_2025", excluded_families=sorted(old),
                order="single-label first, salted SHA256 within strata, larger remaining quota first",
                seed=0, solver_seconds=60, checker_seconds=300, cap_bytes=12_000_000_000,
                instances=sorted(picked, key=lambda r: rank(r["gbd"])))


def lock():
    frozen = json.loads((HERE/"freeze.json").read_bytes())
    if sha(PANEL) != frozen["selection"] or sha(Path(__file__)) != frozen["selector"]:
        raise ValueError("selection changed")
    path = HERE/"inputs.json"
    old = {}
    if path.exists():
        old = {x["gbd"]: {k:v for k,v in x.items() if k not in ("family","result")}
               for x in json.loads(path.read_bytes())["instances"]}
    found = []
    for i, x in enumerate(json.loads(PANEL.read_bytes())["instances"], 1):
        for retry in range(3):
            try:
                entry = fetch(x["gbd"], old.get(x["gbd"]), True)
                break
            except OSError:
                if retry == 2:
                    raise
                time.sleep(3)
        if old and entry["sha256"] != old[x["gbd"]]["sha256"]:
            raise ValueError("source changed")
        found.append(dict(entry, family=x["family"], result=x["result"]))
        print(i, x["gbd"], entry["bytes"], flush=True)
    if not old:
        with path.open("x") as f:
            print(json.dumps(dict(selection=sha(PANEL), instances=found), indent=2), file=f)


if __name__ == "__main__":
    if sys.argv[1:] == ["--lock"]:
        lock()
    else:
        selection = select(HERE.parents[1]/"data/downloads/competition/main25.html")
        if PANEL.exists():
            if json.loads(PANEL.read_bytes()) != selection:
                raise ValueError("stored selection differs")
        else:
            with PANEL.open("x", encoding="utf-8", newline="\n") as f:
                print(json.dumps(selection, indent=2), file=f)
