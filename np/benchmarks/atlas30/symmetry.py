"""Give both rewrite strategies a longer discovery window on the square case."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from np.native_sat.rewrite import run
from .inputs import cases


def measure():
    path = next(x for k,_,x in cases() if k=="189e5991")
    out = []
    for mode in ("adaptive","chain"):
        with TemporaryDirectory(dir=".") as scratch:
            out.append(run.solve(path,Path(scratch)/"sym",mode,"cadical",
                                screen_ms=2500,emit_ms=2500,cap_ms=4000,seconds=15))
    return out


if __name__=="__main__":
    print(json.dumps(measure(),indent=2))
