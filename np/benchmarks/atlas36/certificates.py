"""Run offline rank-to-clique certificates and a secondary deadline control."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from time import perf_counter

from .audit import require
from .run import WORK, check, clauses, route, sha, sources
from np.native_sat.bench import verify_lrat


def schedule(n,k,groups):
    parts = [-1]*n
    for i,group in enumerate(groups):
        for v in group:
            require(1<=v<=n and parts[v-1]==-1, "bad partition")
            parts[v-1] = i
    require(-1 not in parts, "incomplete partition")
    return " ".join(map(str,[n,k,len(groups),*parts]))+"\n"


def rank(exe, src, case, evidence):
    require(sha(src)==evidence["sha256"], "wrong input")
    groups = evidence["witness"]["partition"]
    args = schedule(evidence["vertices"],evidence["target"],groups)
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        proof = Path(tmp)/"proof"
        start = perf_counter()
        raw = subprocess.check_output([exe,src,proof],text=True,input=args,timeout=60)
        emitted = perf_counter()
        base,end,variables = map(int,raw.split())
        h = len(groups)
        require(3*(end-base)==11*h**3-6*h*h-2*h, "tail count")
        verify_lrat(src,proof,timeout=100)
        checked = perf_counter()
        with proof.open("rb") as stream:
            replay = check(clauses(src,case), case["m"], stream)
        strict = perf_counter()
        require(sum(replay[p] for p in ("rat","rup","pure"))==end-case["m"], "length")
        return dict(gbd=case["gbd"], prefix=base-case["m"], hall=end-base,
                    fresh=variables-case["n"], seconds=emitted-start,
                    check_seconds=checked-emitted, replay_seconds=strict-checked,
                    replay=replay, sha256=sha(proof), size=proof.stat().st_size)


def main():
    exe = Path(sys.argv[1]).resolve(strict=True)
    records = Path(sys.argv[2])
    evidence = json.loads(records.read_bytes())
    data = dict(emitter=sha(exe), audit=sha(records), checker=sha(WORK/"lrat-check"),
                front=sha(route.FRONT), ranks=[], sensitivity=[])
    for case,src in sources():
        key = case["gbd"][:8]
        if key=="eaf2f080":
            # Post-hoc stress test. Same 3.2 binary, interleaved runs.
            for ms in (0,1000,1000,0,0,1000):
                with tempfile.TemporaryDirectory(dir=WORK) as tmp:
                    row = route.solve(src,Path(tmp)/"attempt",backend="none",
                                      front_ms=75, proof_ms=ms, seconds=8)
                    stage, = row["stages"]
                    data["sensitivity"].append(dict(gbd=case["gbd"], proof_ms=ms,
                        seconds=row["seconds"], status=row["status"], sha256=row.get("proof_sha256"),
                        extended=bool(stage["stats"].get("proof_extension"))))
        if "partition" in evidence.get(key,{}).get("witness",{}):
            result = rank(exe,src,case,evidence[key])
            print(key,result,flush=True)
            data["ranks"].append(result)
    require(len(data["ranks"])==3 and len(data["sensitivity"])==6,"coverage")
    with Path("certificates.json").open("x") as f:
        json.dump(data,f,indent=2)
        f.write("\n")


if __name__=="__main__":
    main()
