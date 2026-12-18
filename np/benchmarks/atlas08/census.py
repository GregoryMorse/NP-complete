"""Development checks only, on the 20 retired families from Atlas 0.6."""
from pathlib import Path
import json
import subprocess
import tempfile
from time import perf_counter

from np.benchmarks.atlas06.cases import cases
from np.benchmarks.blind25.data import WORK, cnf
from np.native_sat.build import sha
from np.native_sat.rewrite.run import BINARY, metadata

KEYS = "k r width passes power runner multiplicity slice".split()


def scan():
    records = []
    for case in cases():
        src = cnf(case["gbd"])
        if sha(src) != case["sha256"]:
            raise ValueError("input changed")
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            root = Path(tmp)/"candidate"
            start = perf_counter()
            subprocess.run([BINARY, "adaptive", "lrat", src, root], check=True, timeout=6)
            row = dict(family=case["family"], gbd=case["gbd"], seconds=perf_counter()-start)
            if (root/"stats").exists():
                info, mapping = metadata(root)
                spec = dict(zip(KEYS, map(int, (root/"ready").read_text().split()), strict=True))
                row.update(**info, **spec, support=len(mapping), prefix_sha256=sha(root/"prefix"),
                           prefix_bytes=(root/"prefix").stat().st_size, cnf_sha256=sha(root/"rewrite.cnf"))
            records.append(row)
    return records


if __name__ == "__main__":
    print(json.dumps(scan(), indent=2))
