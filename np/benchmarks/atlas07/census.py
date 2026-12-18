"""Run bounded group discovery on the retired, hash-locked Atlas 0.6 inputs."""
import json
from pathlib import Path
import subprocess
import tempfile
from time import perf_counter

from np.benchmarks.atlas06.cases import cases
from np.benchmarks.blind25.data import WORK, cnf
from np.native_sat.build import sha
from np.native_sat.rewrite.run import BINARY, metadata

HERE = Path(__file__).resolve().parent


def scan():
    records = []
    for case in cases():
        src = cnf(case["gbd"])
        if sha(src) != case["sha256"]:
            raise ValueError("input changed")
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            root = Path(tmp)/"candidate"
            start = perf_counter()
            subprocess.run([BINARY, "chain", "lrat", src, root], check=True, timeout=5)
            row = dict(family=case["family"], gbd=case["gbd"], seconds=perf_counter()-start)
            if (root/"stats").exists():
                info, mapping = metadata(root)
                rows = (root/"blocks").read_text().splitlines()
                row.update(**info, k=len(rows), r=len(rows[0].split())-1, support=len(mapping),
                           prefix_sha256=sha(root/"prefix"), prefix_bytes=(root/"prefix").stat().st_size,
                           blocks_sha256=sha(root/"blocks"), cnf_sha256=sha(root/"rewrite.cnf"))
            records.append(row)
    return records


if __name__ == "__main__":
    print(json.dumps(scan(), indent=2))
