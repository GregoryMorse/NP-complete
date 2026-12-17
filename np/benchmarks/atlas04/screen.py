"""Measure only the frozen support screen after scoring, including solver timeouts."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from np.benchmarks.blind25.data import cnf, sha
from np.benchmarks.atlas04.report import HERE, NEON, populations, read, require


def measure(solver):
    native = HERE.parents[1] / "native_sat"
    hashes = read("freeze")["sources"]
    for name in ("input.hpp", "support_engine.hpp", "support_lift.hpp", "atlas.hpp"):
        require(sha(native / name) == hashes[name], f"changed {name}")
    records = []
    development, fresh = populations()
    with tempfile.TemporaryDirectory() as tmp:
        unused = Path(tmp) / "unused.lrat"
        for suite, item in development + fresh:
            src = cnf(item["gbd"])
            require(sha(src) == item["sha256"], "DIMACS changed")
            row = dict(suite=suite, gbd=item["gbd"], seconds=[])
            for _ in range(5):
                p = subprocess.run([solver, src, unused, "gate"], check=True,
                                   capture_output=True, timeout=5)
                sample = json.loads(p.stdout)
                require(sample["screened"] and not sample["scans"] and not unused.exists(),
                        "gate-only mode ran a search")
                for k in ("vars", "clauses", "sample", "sample_binary", "passed"):
                    require(row.setdefault(k, sample[k]) == sample[k], "unstable sample")
                row["seconds"].append(sample["screen"])
            records.append(row)
    return dict(exe=sha(solver), wrapper=sha(NEON / "support.cpp"), freeze=sha(HERE / "freeze.json"),
                script=sha(Path(__file__)), records=records)


if __name__ == "__main__":
    print(json.dumps(measure(Path(sys.argv[1]).resolve()), indent=2))
