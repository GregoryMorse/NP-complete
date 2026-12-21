"""Replay offline clique lower bounds against the four original, now retired CNFs."""
import json
from pathlib import Path
import sys

from np.benchmarks.atlas08.panel import cnf
from np.benchmarks.atlas36 import audit
from np.native_sat.build import sha

HERE = Path(__file__).resolve().parent


def audit_cases(manifest, known=None):
    out = {}
    for row in json.loads(manifest.read_bytes())["instances"]:
        n, k = map(int, row["filename"].split(".")[0].split("-")[2::2])
        gbd = row["gbd"]
        src = cnf(gbd)
        audit.require(sha(src) == row["sha256"], "CNF drift")
        adj = audit.graph(audit.clauses(src, row), n, k)
        cliques = audit.maximal(adj)
        proof = known[gbd]["witness"] if known is not None else audit.discover(n, k, cliques)
        summary = audit.certify(adj, cliques, k, proof)
        print(gbd[:8], n, k, len(cliques), summary, flush=True)
        out[gbd] = dict(n=n, k=k, edges=sum(map(len, adj.values()))//2, maximal=len(cliques),
                        sha256=row["sha256"], witness=proof, **summary)
    return out


if __name__ == "__main__":
    if sys.argv[1:] == ["--generate"]:
        out = audit_cases(HERE / "inputs.json")
        with Path("bounds.json").open("x", newline="\n") as f:
            print(json.dumps(out, indent=2), file=f)
    elif not sys.argv[1:]:
        expected = json.loads((HERE / "bounds.json").read_bytes())
        audit.require(audit_cases(HERE / "inputs.json", expected) == expected, "witness drift")
    else:
        raise SystemExit("use no arguments to replay or --generate to propose new bounds")
