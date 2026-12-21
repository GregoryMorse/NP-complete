"""Separate stricter recheck of all structural UNSAT traces in a locked shard."""
from pathlib import Path
import json
import tempfile

from np.benchmarks.atlas33.strict import check, clauses
from np.benchmarks.atlas43.run import LOCK, OUT, PLAN, base, cnf, identity, route, sha


def main():
    if identity()!=json.loads(PLAN.read_bytes()):
        raise RuntimeError("toolchain changed")
    panel=json.loads(OUT.read_bytes())
    if panel["lock"]!=sha(LOCK):
        raise RuntimeError("input lock changed")
    cases={c["gbd"]:c for c in json.loads(LOCK.read_bytes())["instances"]}
    expected={}
    for t in panel["trials"]:
        if t.get("engine")=="front" and t["status"]=="UNSAT":
            g=t["gbd"]
            if expected.setdefault(g,t["proof_sha256"])!=t["proof_sha256"]:
                raise RuntimeError("distinct traces for one case")
    audits=[]
    for g,digest in sorted(expected.items()):
        src=cnf(g)
        c=cases[g]
        if sha(src)!=c["sha256"]:
            raise RuntimeError("input changed")
        with tempfile.TemporaryDirectory(dir=".") as name:
            dest=Path(name)/"case"
            r=route.solve(src,dest,backend="none",front_ms=5000)
            if r["status"]!="UNSAT" or r["proof_sha256"]!=digest:
                raise RuntimeError("replay differs from scored trace")
            with (dest/"front/proof").open("rb") as f:
                counts=check(clauses(src,c),c["m"],f)
            audits.append(dict(gbd=g,proof_sha256=digest,**counts))
    base.save(Path("strict.json"),dict(primary=sha(OUT),traces=audits))


if __name__=="__main__":
    main()
