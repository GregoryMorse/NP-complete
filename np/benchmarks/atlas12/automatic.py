"""Confirm the unscored automatic trigger on the retired Lights Out miss."""
import json
from pathlib import Path
import tempfile
from time import perf_counter

from np.benchmarks.atlas08.panel import cnf
from np.native_sat import route
from np.native_sat.bench import verify_lrat
from np.native_sat.build import sha
from np.native_sat.rewrite.run import screen

HERE=Path(__file__).parent


def replay(executable):
    probe=next(x for x in json.loads((HERE/"confirmed.json").read_bytes()) if x.get("option"))
    case=next(x for x in json.loads((HERE/"inputs1.json").read_bytes())["instances"]
              if x["gbd"]==probe["gbd"])
    src=cnf(case["gbd"])
    if sha(src)!=case["sha256"]:
        raise ValueError("wrong input")
    route.BINARIES["front"]=executable.resolve(strict=True)
    with tempfile.TemporaryDirectory() as work:
        path=Path(work)
        timeout,_=screen(src)
        start=perf_counter()
        status,end,stats=route.attempt("front",src,path,start+timeout,0)
        proof=path/"proof"
        if status!="UNSAT" or sha(proof)!=probe["sha256"]:
            raise ValueError("proof mismatch")
        t=perf_counter()
        verify_lrat(src,proof,timeout=60)
        return dict(gbd=case["gbd"],status=status,steps=stats["proof_steps"],
                    core=stats["core_rows"],sha256=probe["sha256"],seconds=end-start,
                    check_s=perf_counter()-t,cap=timeout,binary=sha(executable))


if __name__=="__main__":
    import sys
    print(json.dumps(replay(Path(sys.argv[1])),indent=2))
