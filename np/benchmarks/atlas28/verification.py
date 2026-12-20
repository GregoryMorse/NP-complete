"""Summarize paired import, proof and Linux cgroup controls from a clean run."""
import json
from pathlib import Path
import re
from .puzzle import snapshot
from np.native_sat.build import WORK, sha


def cost(file):
    seconds,rss = Path(file).read_text().split()
    return dict(seconds=float(seconds),rss_kib=int(rss))


def backend(base):
    log = Path(base+".log").read_text()
    if "Finished with result: oom-kill" in log:
        status = "OOM"
    elif "code=exited/status=124" in log:
        status = "TIMEOUT"
    else:
        raise ValueError(f"{base} requires a new answer check")
    return dict(status=status,service_runtime=re.search(r"Service runtime: (.+)",log)[1])


def collect():
    records = {}
    for name in ("02f6ca52","889b6d29"):
        source = snapshot(name)
        digest = sha(Path(name+".cnf"))
        if digest!=source["sha256"]:
            raise ValueError("unrecognized verification input")
        record = dict(input=digest, n=source["n"], m=source["m"])
        records[name] = record
        if name=="02f6ca52":
            record["original"] = dict(load=cost(name+".load"),solver=backend("raw"))
        for mode in ("units","both"):
            key = name+"-"+mode
            stem = "v2-"+key
            data = json.loads(Path(stem+".report").read_bytes())
            text = Path(stem+".check").read_text().strip()
            if text!=f"VERIFIED {data['prefix']} RUP, {data['rows']} projected clauses":
                raise ValueError("wire replay missing")
            data.update(prepare=cost(stem+".cost"), check=cost(stem+".checktime"))
            for ext in ("cnf","lrat","map"):
                file = Path(stem+"."+ext)
                data[ext] = dict(sha256=sha(file),bytes=file.stat().st_size)
            if name=="02f6ca52":
                data["load"] = cost(stem+".load")
            if Path(stem+".log").exists():
                data["solver"] = backend(stem)
            else:
                if sha(Path(key+".cnf"))!=data["cnf"]["sha256"]:
                    raise ValueError("backend input mismatch")
                data["solver"] = backend(key)
            record[mode] = data
    return dict(cadical=sha(WORK/"cadical"),functional=sha(Path("functional")),
                replay=sha(Path("replay")),memory_bytes=4000000000,timeout_s=60,records=records)


if __name__=="__main__":
    print(json.dumps(collect(),indent=2))
