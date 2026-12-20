"""Post-score visit-count sensitivity on the diagnostic SAT search."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from np.benchmarks.atlas08.panel import cnf
from np.benchmarks.atlas29.replay import evaluate
from np.native_sat import route
from np.native_sat.build import sha
from .horizon import build


def main():
    directory = Path.cwd()/"visits"
    build(directory, "transport_cost.hpp", b"limit=500000", b"limit=20000000")
    program = directory/"np/tmp/native-sat-v1/atlas-front"
    case, = [c for c in json.loads(Path("inputs.json").read_bytes())["instances"]
             if c["gbd"].startswith("c5905895")]
    path = cnf(case["gbd"])
    if sha(path) != case["sha256"] or case["result"] != "unknown":
        raise ValueError("unexpected input")
    route.BINARIES["front"] = program
    with TemporaryDirectory(dir=".") as scratch:
        row = route.solve(path, Path(scratch)/"trial", backend="none", front_ms=1000)
    return dict(gbd=case["gbd"], input=sha(path), front=sha(program), trial=row,
                replay=evaluate(path, case, program))


if __name__ == "__main__":
    print(json.dumps(main(),indent=2))
