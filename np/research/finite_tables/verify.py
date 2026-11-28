"""Replay the native first-true prototype against the canonical proof receipt."""

from hashlib import sha256
import json
from pathlib import Path

from np.optimality.memory import limit_memory, peak_memory
from .check_star_tables import audit


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def main():
    memory = limit_memory(200)
    formal = ROOT / "np/formal/verification.json"
    current = json.loads(formal.read_text(encoding="utf-8"))
    assert current["successful"] and current["csp_table_cross_language"]
    assert all(sha256((formal.parent.parent / p).read_bytes()).hexdigest() == h
               for p, h in current["sha256"].items())
    declarations = {k: v for k, v in current["audited_declarations"].items()
                    if k.startswith("NPFormal.FirstTrueStar.")}
    assert "NPFormal.FirstTrueStar.cloned_tuple_count" in declarations
    evidence = audit()
    files = [formal, Path(__file__).resolve(), HERE / "check_star_tables.py", HERE / "star_tables.py"]
    report = dict(successful=True, canonical_admission=True, adds_lean_coverage=False,
                  audited_declarations=declarations, native_star=evidence,
                  csp_table_cross_language=current["csp_table_cross_language"], memory=memory,
                  peak_job_commit_bytes=peak_memory(),
                  sha256={p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in files})
    (HERE / "verification.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(evidence)


if __name__ == "__main__":
    main()
