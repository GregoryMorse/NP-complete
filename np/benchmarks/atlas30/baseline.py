"""Retest the stock 2.7 frontend and opt-in rewrite on four retired misses."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from np.native_sat import route
from np.native_sat.rewrite import run
from .inputs import cases, HERE


def measure():
    bins = {name:route.sha(f) for name,f in {"27":route.FRONT, "rewrite":run.BINARY,
            "solver":route.BINARIES["cadical"], "lrat":route.checker(True)}.items()}
    pins = json.loads((HERE.parent/"atlas29/freeze.json").read_bytes())["binaries"]
    if any(v != pins[k] for k,v in bins.items() if k != "rewrite"):
        raise ValueError("unexpected binary")
    out = dict(binaries=bins, cases={})
    for key,case,path in cases():
        record = out["cases"][key] = dict(input=case["sha256"])
        with TemporaryDirectory(dir=".") as name:
            folder = Path(name)
            record["raw"] = route.solve(path,folder/"raw",backend="none",front_ms=12500,seconds=15)
            if key=="189e5991":
                record["symmetry"] = run.solve(path,folder/"adaptive","adaptive","cadical",seconds=12)
            if key=="0a11a3dc":
                record["four"] = route.solve(path,folder/"long",backend="none",front_ms=4000)
    return out


if __name__ == "__main__":
    print(json.dumps(measure(),indent=2))
