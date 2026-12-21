"""Default screen plus a separate strict check of the restored Hall proof."""
from pathlib import Path
import tempfile

from np.benchmarks.atlas08.run import save
from np.benchmarks.blind25.data import cnf
from np.benchmarks.atlas33.strict import clauses, check
from np.native_sat import route
from np.native_sat.build import sha
from .inputs import cases, PHP


def main():
    c=cases[PHP]
    src=cnf(c["gbd"])
    if sha(src)!=c["sha256"]:
        raise ValueError("input drift")
    out=[]
    with tempfile.TemporaryDirectory(dir=".") as name:
        for i in range(3):
            dest=Path(name)/str(i)
            r=route.solve(src,dest,backend="none")
            if r["status"]!="UNSAT" or r["stages"][0]["stats"]["path"]!="restored-hall":
                raise ValueError(r)
            with (dest/"front/proof").open("rb") as f:
                strict=check(clauses(src,c),c["m"],f)
            out.append(dict(strict=strict,**r))
    save(Path("hall.json"),dict(front=sha(route.FRONT),gbd=c["gbd"],trials=out))


if __name__=="__main__":
    main()
