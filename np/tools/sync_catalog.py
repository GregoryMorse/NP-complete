"""Regenerate ranked_catalog.csv and the full catalog.csv view.

Run from any directory: python np/tools/sync_catalog.py
This does not download sources or promote proof/implementation status.
"""

import csv
import json
from pathlib import Path

from catalog_views import write_full_catalog


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    active_k = json.loads((root / "reductions.json").read_text(encoding="utf-8"))["frontier"]["implemented_k"]
    frontier=json.loads((root / "reductions.json").read_text(encoding="utf-8"))["frontier"]
    implemented=set(frontier.get("implemented_problem_ids",[]))
    rows = []
    for line in (root / "PROBLEMS.md").read_text(encoding="utf-8").splitlines():
        if not line.startswith("| "):
            continue
        cells = [cell.strip() for cell in line.strip("|").split("|")]
        if not cells[0].isdigit():
            continue
        if len(cells) != 4:
            raise ValueError(f"malformed ranked row: {line}")
        rank, problem_id, question, evidence = cells
        rows.append({"rank": rank, "id": problem_id.strip("`"), "question": question,
                     "evidence": evidence,
                     "status": ("implemented_baseline" if int(rank) <= active_k or problem_id.strip("`") in implemented else
                                "implemented_native_and_outgoing_reduction" if problem_id.strip("`") in (
                                    "directed-hamiltonian-path","undirected-hamiltonian-path") else
                                "variant_proof_audit_pending" if "Q" in evidence else
                                "executable_specification_pending")})
    if len(rows) != 100 or [int(row["rank"]) for row in rows] != list(range(1, 101)):
        raise ValueError("expected the 100 consecutive ranked entries")
    with (root / "ranked_catalog.csv").open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=("rank", "id", "question", "evidence", "status"))
        writer.writeheader()
        writer.writerows(rows)
    full_count = write_full_catalog(root)
    print(f"Wrote {len(rows)} queue entries to ranked_catalog.csv and {full_count} source records to catalog.csv")


if __name__ == "__main__":
    main()
