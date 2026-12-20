"""Replay the three RUP prefixes offline, without trusting the detector."""
from hashlib import sha256
import json
import lzma
from .cases import HERE, cases
from .units import Prefix


def load(key,meta,kind):
    data = lzma.decompress((HERE/"certificates"/f"{key}.{kind}.xz").read_bytes())
    field = "prefix_sha256" if kind=="lrat" else "slice_sha256"
    if sha256(data).hexdigest()!=meta[field]:
        raise ValueError(f"{key} {kind} drift")
    return data


def replay(key,meta):
    prefix = Prefix(meta["clauses"])
    raw = json.loads(load(key,meta,"rows"))
    prefix.original = {int(i):row for i,row in raw.items()}
    for i in prefix.original:
        if not 1<=i<=prefix.m:
            raise ValueError("invalid input ID")
        prefix.use(i)
    for line in load(key,meta,"lrat").splitlines():
        id,*data = map(int,line.split())
        cut = data.index(0)
        if not cut or data[-1] or data.count(0)!=2:
            raise ValueError("expected a nonempty RUP consequence")
        if id!=prefix.add(data[:cut],data[cut+1:-1]):
            raise ValueError("invalid numbering")
    if len(prefix.steps)!=meta["steps"] or len(raw)!=meta["sources"]:
        raise ValueError("wrong prefix size")
    if [prefix.db[prefix.ids[i]] for i in meta["goals"]]!=meta["targets"]:
        raise ValueError("wrong conclusions")
    return len(meta["goals"])


def all_prefixes():
    report = json.loads((HERE/"units.json").read_bytes())
    inputs = cases()
    key, = [r["gbd"] for r in inputs if r["family"]=="baseball-lineup"]
    return {k[:8]:replay(k[:8],r) for k,r in
            [(key,report["raw"]),*report["residuals"].items()] if r["targets"]}


if __name__=="__main__":
    print(all_prefixes())
