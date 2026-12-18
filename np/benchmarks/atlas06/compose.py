"""Replay a signed symmetry prefix followed by an independent Hall refutation."""
import argparse
import json
import lzma
from pathlib import Path
import subprocess
import tempfile
from time import perf_counter

from np.benchmarks.blind25.data import WORK, cnf
from np.native_sat import route
from np.native_sat.bench import verify_lrat
from np.native_sat.build import sha
from np.native_sat.rewrite.run import BINARY, metadata
from .cases import cases, HERE


def compose(case, directory, save):
    src = cnf(case["gbd"])
    if sha(src) != case["sha256"]:
        raise ValueError("input changed")
    path = directory/(case["family"]+".lrat.xz")
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        root = Path(tmp)/"work"
        if not save:
            trace = Path(tmp)/"proof"
            trace.write_bytes(lzma.decompress(path.read_bytes()))
            verify_lrat(src, trace)
            return
        subprocess.run([BINARY, "sym", "lrat", src, root], check=True)
        info, mapping = metadata(root)
        backend = root/"backend"
        backend.mkdir()
        status, _, stats = route.attempt("front", root/"rewrite.cnf", backend, perf_counter()+5, 0)
        if status != "UNSAT" or stats["path"] != "hall":
            raise ValueError((status, stats))
        subprocess.run([BINARY, "join", root], check=True)
        trace = root/"prefix"
        verify_lrat(src, trace)
        data = trace.read_bytes()
        with path.open("xb") as f:
            f.write(lzma.compress(data, preset=5))
        additions = sum(line.split()[1] != b"d" for line in data.splitlines())
        return dict(family=case["family"], gbd=case["gbd"], **info, support=len(mapping),
                    total_additions=additions, trace_bytes=len(data), trace_sha256=sha(trace),
                    archive=path.name, digest=sha(path), backend=stats["path"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", type=Path, help="create a new proof archive directory")
    args = parser.parse_args()
    directory = args.save or HERE/"certificates"
    if args.save:
        directory.mkdir()
    records = [compose(c, directory, bool(args.save)) for c in cases()
               if c["family"] in ("fpga-routing", "pigeon-hole")]
    if args.save:
        (directory/"index.json").write_text(json.dumps(records, indent=2)+"\n")
    print("Both end-to-end proofs verified against the original CNFs.")
