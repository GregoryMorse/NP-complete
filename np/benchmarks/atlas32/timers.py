"""Cache the solver's rounded internal timers for cutoff sensitivity checks."""
import json
import re

from .experiment import OUT, sha


def read_clocks(text):
    times = {}
    for key in ("process", "real"):
        value, = re.findall(r"^c total " + key + r" time since initialization:\s+([\d.]+)\s+seconds",
                            text, re.M)
        times[key] = float(value)
    return times


if __name__ == "__main__":
    clocks = {}
    for name in ("records", "controls"):
        for record in json.loads((OUT/(name+".json")).read_bytes())["records"]:
            log = OUT / (record["id"]+".log")
            if sha(log) != record["log_sha256"]:
                raise ValueError("solver log changed")
            clocks[record["id"]] = read_clocks(log.read_text())
    (OUT/"timers.json").write_text(json.dumps(clocks, indent=1) + "\n")
