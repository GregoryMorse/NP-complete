"""Post-selection follow-up on the remaining known-SAT slice of study 43."""
from pathlib import Path
import sys
import os
from concurrent.futures import ThreadPoolExecutor

from . import phases as p
from .inputs import fetch,cases,SWINGS

CONTROL=[i for i,c in enumerate(cases) if c["result"]=="sat" and i not in SWINGS]
assert len(CONTROL)==35


def main():
    job,shard=sys.argv[1],int(sys.argv[2])
    ids=CONTROL[shard::2]
    if job=="fetch":
        with ThreadPoolExecutor(3) as pool:
            list(pool.map(fetch,ids))
        return
    if job!="run" or Path("phase.json").exists():
        raise ValueError("use a separate working directory")
    # Keep both seeds of each formula on the same core, in order.
    arms={a:p.ARMS[a] for a in ("default","target2")}
    p.ARMS=arms
    p.SWINGS=ids
    p.SEEDS=(0,1)
    if os.getloadavg()[0]>12:
        raise RuntimeError("defer while busy")
    binary=p.sha(p.route.BINARIES["cadical"])
    if binary!=p.read("freeze")["binaries"]["solver"]:
        raise RuntimeError("solver drift")
    total=int(Path("/proc/meminfo").read_text().split("MemTotal:")[1].split()[0])*1024
    if 2*(len(ids)*p.CAP+20_000_000_000)>total:
        raise RuntimeError("host memory guard")
    for i in ids:
        if p.sha(p.cnf(cases[i]["gbd"]))!=cases[i]["sha256"]:
            raise RuntimeError("input drift")
    def lane(item):
        j,i=item
        return [r for s in p.SEEDS for r in p.block((j,(i,s)))]
    with ThreadPoolExecutor(len(ids)) as pool:
        trials=[r for group in pool.map(lane,enumerate(ids)) for r in group]
    p.save(Path("control.json"),dict(shard=shard,binary=binary,runner=p.sha(Path(__file__)),
           worker=p.sha(Path(p.__file__)),cap=p.CAP,seconds=60,arms=arms,trials=trials))


if __name__=="__main__":
    main()
