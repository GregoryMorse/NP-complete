"""Post-score Sinz-only diagnostic. Run against the same 64 input hashes."""
from hashlib import sha256
import json
from pathlib import Path
from random import Random
import tempfile

from .run import WORK, route, sha, trial, synthetic, FAMILIES, sinz, encode, NEW, CONTROL, CHECKER


def main():
    frozen = Path("results41.json")
    data = json.loads(frozen.read_bytes())
    if data["front"]!=NEW or sha(Path(route.__file__))!=CONTROL or sha(WORK/"lrat-check")!=CHECKER:
        raise ValueError("baseline changed")
    cases = list(enumerate(data["sinz"]))
    Random(350194).shuffle(cases)
    seen = {}
    out = dict(baseline=sha(frozen),front=sha(route.FRONT),controller=CONTROL,
               checker=CHECKER,trials=[],replay=seen)
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        path = Path(tmp)/"input.cnf"
        for i,c in cases:
            seed,n,edges = synthetic(FAMILIES[i//8],(i//2)%4)
            raw = encode(*sinz(n,c["k"],edges,True,True),seed=seed)
            if sha256(raw).hexdigest()!=c["sha256"]:
                raise ValueError("Sinz input drift")
            path.write_bytes(raw)
            out["trials"].append(trial(path,c,"351",route.FRONT,seen))
    with Path("sparse41.json").open("x") as f:
        print(json.dumps(out,indent=2),file=f)


if __name__=="__main__":
    main()
