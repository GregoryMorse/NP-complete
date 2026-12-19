"""Independently recover the signed interval certificates and deletion models."""
import json
from pathlib import Path

from .interval import census, read, base
from np.native_sat.build import sha


def witnesses():
    lock = Path("transferinputs.json")
    rows = []
    for c in json.loads(lock.read_bytes())["instances"]:
        path = base.cnf(c["gbd"])
        if sha(path)!=c["sha256"]:
            raise ValueError("input drift")
        clauses=list(read(path))
        if len(clauses)!=c["m"]:
            raise ValueError("wrong number of clauses")
        rows.append(dict(key=c["gbd"][:8],audit=census(clauses),
                         controls=census(clauses,deletions=True)))
    return dict(lock=sha(lock),cases=rows)


if __name__=="__main__":
    base.save(Path("witnesses.json"),witnesses())
