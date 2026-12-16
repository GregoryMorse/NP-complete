"""Post-hoc diagnostic on the frozen Main Track timeout. No competition credit."""
import hashlib
from io import BytesIO
import json
from pathlib import Path
import time

from np.competitive_sat import read_dimacs
from np.native_sat.build import HERE, sha
from np.native_sat.public import cases
from np.optimality.memory import limit_memory, peak_memory
from np.preprocessing.parity_graph import check_refutation, solve


def main():
    report = dict(memory=limit_memory(1800), certificate_type="CNF implied XOR sum, not DRAT",
                  sources={f.name: sha(f) for f in (Path(__file__), HERE.parent/"preprocessing/parity_graph.py",
                           HERE.parent/"preprocessing/affine.py", HERE.parent/"competitive_sat.py")})
    family, name, data = next(c for c in cases("main2025") if c[0] == "main2025/tseitin-formulas")
    report.update(family=family, name=name, sha256=hashlib.sha256(data).hexdigest())
    start = time.perf_counter()
    p = read_dimacs(row.decode("ascii") for row in BytesIO(data))
    answer = solve(p)
    elapsed = time.perf_counter() - start
    if not answer.refutation or answer.model is not None:
        raise RuntimeError("no refutation")
    # Replay the serialized artifact, with the original input as the only premise.
    proof = "".join(" ".join(map(str, (*xs, bit))) + "\n" for xs,bit in answer.refutation).encode("ascii")
    start = time.perf_counter()
    rows = (tuple(map(int, row.split())) for row in proof.splitlines())
    if not check_refutation(p, tuple((r[:-1], r[-1]) for r in rows)):
        raise RuntimeError("refutation failed to replay")
    checked = time.perf_counter() - start
    report.update(nvars=p.nvars, clauses=len(p.clauses), equations=len(answer.refutation),
                  odd_charges=sum(b for _, b in answer.refutation), proof_bytes=len(proof),
                  proof_sha256=hashlib.sha256(proof).hexdigest(), peak_bytes=peak_memory(),
                  parse_solve_seconds=round(elapsed, 6), replay_seconds=round(checked, 6))
    output = HERE.parent / "tmp" / "tseitin.xor"
    output.parent.mkdir(exist_ok=True, parents=True)
    output.write_bytes(proof)
    dest = HERE.parent / "results" / "atlas-sat-parity-graph.json"
    dest.write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8", newline="\n")
    print(report)


if __name__ == "__main__":
    main()
