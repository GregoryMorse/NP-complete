"""Check the canonical receipt for the promoted reverse CSP compiler."""

from hashlib import sha256
import json
from pathlib import Path


FORMAL = Path(__file__).resolve().parents[2] / "formal"


def audit():
    receipt = json.loads((FORMAL / "verification.json").read_text(encoding="utf-8"))
    assert receipt["successful"]
    changed = [name for name, digest in receipt["sha256"].items()
               if not (FORMAL.parent / name).is_file()
               or sha256((FORMAL.parent / name).read_bytes()).hexdigest() != digest]
    assert not changed, f"Refresh the canonical audit with np/formal/verify.py. Changed inputs: {changed}"
    assert {"NPFormal.CSPCNFCosts.output_source_parameters",
            "NPFormal.OneHotBounds.pairwise_optimal",
            "NPFormal.FirstTrueStar.uniform_arbitrary_tuples"} <= receipt["audited_declarations"].keys()
    print(json.dumps(receipt["csp_table_cross_language"]["reverse"], indent=2))


if __name__ == "__main__":
    audit()
