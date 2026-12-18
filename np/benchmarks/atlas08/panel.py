"""Main 2026 metadata selection. Fetch only after freezing all runners and tools."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import lzma
from pathlib import Path
import sys
import tempfile
import time
from urllib.request import urlopen

from np.benchmarks.atlas04.panel import Table, SNAPSHOT
from np.benchmarks.blind25.data import BASE, WORK, cnf, copy_stream
from np.native_sat.build import sha

HERE = Path(__file__).resolve().parent
CURRENT = "fd35d08a982d9850c051e83e1997f2165ccb2bcce37a7ce5ff0db271f411667b"
EXCLUDE = {"cryptography-ascon", "cryptography-cbmc", "satcoin", "prime-factoring",
           "syndrome-decoding", "minimum-disagreement-parity", "van-der-waerden"}


def rank(x):
    return sha256(("atlas08-main26-v1/"+x).encode()).hexdigest()


def table(path, target):
    if sha(path) != target:
        raise ValueError("metadata changed")
    t = Table()
    t.feed(path.read_text(encoding="utf-8"))
    if len(t.rows) != 400:
        raise ValueError("expected 400 records")
    return t.rows


def select(previous, current):
    old = table(previous, SNAPSHOT)
    ids, iso, families = ({r[i] for r in old} for i in range(3))
    pool = {}
    for gbd, h, family, _, result, *_, name, track in table(current, CURRENT):
        if gbd in ids or h in iso or family in families | EXCLUDE or result not in ("sat", "unsat"):
            continue
        if "main_2026" not in track or len(gbd)!=32 or not all(c in "0123456789abcdef" for c in gbd):
            raise ValueError("unexpected record")
        pool.setdefault(family, []).append(dict(gbd=gbd, isohash=h, family=family,
                                               result=result, filename=name.split(",")[0]))
    rows = []
    for family in sorted(pool,key=lambda f:(len({x["result"] for x in pool[f]}),rank(f))):
        pick = min((x for x in pool[family] if x["isohash"] not in iso),
                   key=lambda x:(x["result"]!="sat",rank(x["gbd"])))
        rows.append(pick)
        iso.add(pick["isohash"])
    if len(rows)!=44 or sum(c["result"]=="sat" for c in rows)!=20:
        raise ValueError("population changed")
    return dict(previous=SNAPSHOT, current=CURRENT, excluded=sorted(EXCLUDE),
                source="https://benchmark-database.de/?context=cnf&track=main_2026",
                instances=sorted(rows,key=lambda x:rank(x["gbd"])))


def cases(shard):
    return json.loads((HERE/"selection.json").read_bytes())["instances"][shard::2]


def get(case):
    gbd = case["gbd"]
    path = cnf(gbd)
    path.parent.mkdir(parents=True,exist_ok=True)
    packed = path.with_suffix(".cnf.xz")
    for trial in range(4):
        try:
            with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
                if not packed.exists():
                    p = Path(tmp)/"source"
                    with urlopen(BASE+gbd,timeout=150) as f:
                        copy_stream(f,p,1_500_000_000)
                    with p.open("rb") as f:
                        if f.read(6)!=b"\xfd7zXZ\x00":
                            raise ValueError("not an xz archive")
                    p.rename(packed)
                if not path.exists():
                    raw = Path(tmp)/"input"
                    with lzma.open(packed) as f:
                        copy_stream(f,raw,10_000_000_000)
                    raw.rename(path)
                break
        except (OSError,ValueError,EOFError):
            if trial==3:
                raise
            time.sleep(2**trial)
    with path.open("rb") as f:
        header = next(l for l in f if l.startswith(b"p ")).split()
    if header[:2]!=[b"p",b"cnf"] or len(header)!=4:
        raise ValueError("invalid DIMACS")
    row = dict(**case, sha256=sha(path), bytes=path.stat().st_size, n=int(header[2]), m=int(header[3]),
               xz_sha256=sha(packed), xz_bytes=packed.stat().st_size)
    print(gbd, row["bytes"],flush=True)
    return row


def lock(shard):
    from .run import frozen
    frozen()
    with ThreadPoolExecutor(4) as pool:
        rows = list(pool.map(get,cases(shard)))
    digest = sha(HERE/"selection.json")
    path = WORK/f"inputs{shard}.json"
    data = dict(selection=digest, instances=rows)
    if path.exists():
        if json.loads(path.read_bytes()) != data:
            raise ValueError("inputs changed")
    else:
        path.write_text(json.dumps(data,indent=2)+"\n")


if __name__=="__main__":
    if sys.argv[1]=="select":
        data = select(*map(Path,sys.argv[2:]))
        with (HERE/"selection.json").open("x", newline="\n") as f:
            print(json.dumps(data,indent=2),file=f)
    elif sys.argv[1]=="lock":
        lock(int(sys.argv[2]))
