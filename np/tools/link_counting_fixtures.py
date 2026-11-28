"""Link every primitive to named positive and strict-counting cases."""

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.testing.fixtures import cases


def main():
    path = ROOT / "reductions.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    fixtures = cases()
    for entry in data["implementations"]:
        source = entry["source"]
        positive = entry.get("preferred_positive_fixture", source + "/nontrivial")
        if positive not in fixtures or fixtures[positive].expected_count < 1:
            positive = source + "/positive-minimal"
        if fixtures[positive].expected_count < 1:
            raise AssertionError(("no positive source case", entry["id"]))
        entry["positive_fixture"] = positive
        if entry["counting"] == "bijective":
            continue
        strict = positive
        if entry["id"] == "R02D":
            strict = "sat/four-literal-count-increase"
        elif entry["id"] == "H04F":
            strict = "undirected-hamiltonian-cycle/dense-k4-size-advantage"
        elif entry["function"] in ("cnf_to_directed_cycle", "cnf_to_undirected_cycle"):
            strict = source + "/two-literal-count-increase"
        entry["strict_fixture"] = strict
        candidates = [
            r
            for r in data["implementations"]
            if r["source"] == source
            and r["target"] == entry["target"]
            and r["counting"] == "bijective"
        ]
        if not candidates:
            candidates = [
                r
                for r in data["implementations"]
                if r["source"] == source
                and r["target"] == "normalized-" + entry["target"]
                and r["counting"] == "bijective"
            ]
        if not candidates:
            raise AssertionError(("no exact comparison", entry["id"]))
        entry["exact_comparison"] = candidates[0]["id"]
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print(
        "Linked counting fixtures for",
        len(data["implementations"]),
        "primitive variants",
    )


if __name__ == "__main__":
    main()
