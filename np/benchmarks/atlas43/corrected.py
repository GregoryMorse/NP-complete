"""Run the corrected frontend alone on all locked inputs with the longer screen."""
import json
from pathlib import Path
import tempfile

from np.benchmarks.atlas43.run import LOCK, OUT, base, cnf, route, sha


def main():
    panel=json.loads(OUT.read_bytes())
    if panel["lock"]!=sha(LOCK):
        raise RuntimeError("input lock changed")
    fixed=Path("fixed/np/tmp/native-sat-v1/atlas-front").resolve(strict=True)
    route.BINARIES["front"]=fixed
    trials=[]
    for c in json.loads(LOCK.read_bytes())["instances"]:
        g=c["gbd"]
        src=cnf(g)
        if sha(src)!=c["sha256"]:
            raise RuntimeError("input changed")
        with tempfile.TemporaryDirectory(dir=".") as name:
            r=route.solve(src,Path(name)/"case",backend="none",front_ms=2000,check_seconds=180)
            if r["status"] in ("SAT","UNSAT") and c["result"] not in ("unknown",r["status"].lower()):
                raise RuntimeError("answer disagreement")
            stage=r["stages"][0]
            trials.append(dict(gbd=g,status=r["status"],seconds=r["seconds"],
                               path=stage["stats"].get("path"),proof=r.get("proof_sha256"),
                               certificate=r.get("certificate")))
    base.save(Path("corrected.json"),dict(primary=sha(OUT),front_ms=2000,front=sha(fixed),trials=trials))


if __name__=="__main__":
    main()
