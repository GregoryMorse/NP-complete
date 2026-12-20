"""Controller-only ablation. Exact same frontend and original 100 ms deadline."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from np.native_sat import route
from .cases import cases, verified


def measure():
    trials = []
    for i,r in enumerate(cases()):
        src = verified(r)
        # Three pairs for earlier 3.0 hits. One for other misses.
        repeats = 3 if r["gbd"][:8] in ("b400f236","0a11a3dc","189e5991","ff5170c6") else 1
        for j in range(repeats):
            for on in [(i+j)%2==0,(i+j)%2!=0]:
                with TemporaryDirectory() as work:
                    t = route.solve(src,Path(work)/"trial",backend="none",
                                    **({} if on else dict(binary_ms=0,support_ms=0)))
                    if t["status"] in ("SAT","UNSAT") and t["status"].lower()!=r["result"]:
                        raise ValueError("label disagreement")
                    stage, = t.pop("stages")
                    t["stats"] = {k:v for k,v in stage["stats"].items() if v}
                    trials.append(dict(gbd=r["gbd"],enabled=on,repeat=j,**t))
    return dict(front=route.sha(route.FRONT),checker=route.sha(route.checker(True)),
                controller=route.sha(Path(route.__file__)),trials=trials)


if __name__=="__main__":
    print(json.dumps(measure(),indent=2))
