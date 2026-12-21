"""Default window check on the retired panel's single late graph proof."""
import json
from pathlib import Path
import tempfile

from .run import HERE, base, cnf, get, route, sha, identity


def main():
    key = "5f6861053fb4ed4fc0b997cd6b505ef4"
    frozen = json.loads((HERE.parent/"atlas42/inputs42.json").read_bytes())
    case, = [c for c in frozen["instances"] if c["gbd"]==key]
    if get({"gbd":key})["sha256"]!=case["sha256"]:
        raise ValueError("input drift")
    with tempfile.TemporaryDirectory(dir=".") as name:
        result = route.solve(cnf(key),Path(name)/"case",backend="none")
        if result["status"]!="UNSAT" or not result["stages"][0]["stats"].get("proof_extension"):
            raise ValueError(result)
        base.save(Path("late.json"),dict(gbd=key,input_sha256=case["sha256"],
                  binaries=identity()["binaries"],proof_ms=route.PROOF_MS,result=result))


if __name__=="__main__":
    main()
