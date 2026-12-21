"""Post-score diagnostic. Replay only inputs that ran out of frontend time."""
from pathlib import Path
import json
import tempfile

from np.benchmarks.atlas43.run import LOCK, OUT, PLAN, base, cnf, identity, route, sha


def main():
    if identity()!=json.loads(PLAN.read_bytes()):
        raise RuntimeError("toolchain changed")
    panel=json.loads(OUT.read_bytes())
    if panel["lock"]!=sha(LOCK):
        raise RuntimeError("input lock changed")
    cases={c["gbd"]:c for c in json.loads(LOCK.read_bytes())["instances"]}
    targets={t["gbd"] for t in panel["trials"] if t["stages"][0]["status"]=="TIMEOUT"}
    audits=[]
    for g in sorted(targets):
        src=cnf(g)
        c=cases[g]
        if sha(src)!=c["sha256"]:
            raise RuntimeError("input changed")
        with tempfile.TemporaryDirectory(dir=".") as name:
            try:
                r=route.solve(src,Path(name)/"case",backend="none",front_ms=2000,check_seconds=180)
            except RuntimeError as err:
                if not str(err).startswith("front exit -11,"):
                    raise
                print(g,str(err),flush=True)
                r=dict(status="CRASH",reason=str(err))
            if r["status"] in ("SAT","UNSAT") and c["result"] not in ("unknown",r["status"].lower()):
                raise RuntimeError("answer disagreement")
            audits.append(dict(gbd=g,**r))
    base.save(Path("screen.json"),dict(primary=sha(OUT),front_ms=2000,trials=audits))


if __name__=="__main__":
    main()
