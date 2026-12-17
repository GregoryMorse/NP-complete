"""Rebuild the reduced cell relation after independently verifying all Hall sets."""
from pathlib import Path
import argparse
import hashlib
import json

from np.preprocessing import double_matching
from np.research.neon.cfi_cells import rows
from np.research.neon.cfi_hall import DIGEST, quotient, verify
from np.research.neon.cfi_support import bits, inspect


def residual(graph,support,live):
    k = len(live)
    cells = [(i,j) for i in range(k) for j in bits(live[i])]
    exclusions = []
    for i,j in cells:
        mask = 0
        for b,(p,q) in enumerate(cells):
            if not (support[k*i+j][p]>>q & 1):
                mask |= 1<<b
        exclusions.append(mask)
    coverage = [sum(1<<a for a,ij in enumerate(cells) if ij[s]==i)
                for s in (0,1) for i in range(k)]
    repro = inspect(coverage,exclusions,32)
    return dict(order=k,cells=cells,aliases=[graph.cells[i][j] for i,j in cells],
                excludes=exclusions,coverage=coverage,
                binary_original=sum(x.bit_count() for x in exclusions)*2,
                support_pass=repro)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf",type=Path)
    parser.add_argument("certificate",type=Path)
    args = parser.parse_args()
    with args.cnf.open("rb") as f:
        if hashlib.file_digest(f,"sha256").hexdigest()!=DIGEST:
            raise ValueError("wrong input")
    with args.cnf.open("rb") as f:
        graph = double_matching.recover(8192,rows(f))
    if not graph:
        raise ValueError("guard failed")
    support = quotient(graph)
    cert = json.loads(args.certificate.read_bytes())
    live = verify(support,cert["rounds"])
    if cert["input_sha256"]!=DIGEST or live!=cert["live"]:
        raise ValueError("mismatch")
    result = residual(graph,support,live)
    result.update(input_sha256=DIGEST,certificate_sha256=hashlib.sha256(args.certificate.read_bytes()).hexdigest(),
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    print(json.dumps(result,separators=(",",":")))


if __name__=="__main__":
    main()
