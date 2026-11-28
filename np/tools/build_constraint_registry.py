"""Register the linear/quadratic/CSP wave, requiring evidence for promotion."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.registry import catalog


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--promote", action="store_true")
    args = parser.parse_args()
    path = ROOT / "reductions.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    previous = {
        r["id"]: r for r in data["implementations"] if r.get("constraint_family")
    }
    entries = [r for r in data["implementations"] if not r.get("constraint_family")]

    def add(identifier, source, target, function, **options):
        row = dict(
            id=identifier,
            source=source,
            target=target,
            function=function,
            options=options,
            counting="bijective",
            direct=True,
            constraint_family=True,
            family="constraints",
            status="candidate",
            witness_argument_recorded=True,
            boundary_tests_passed=False,
            counting_tests_passed=False,
            evidence="CONSTRAINT_FAMILY.md; tests/test_constraint_family.py; fixtures/constraints.json",
            optimality_status="explicit_family_baseline_not_global_optimality",
        )
        for key in ("positive_fixture", "positive_counting_passed"):
            if key in previous.get(identifier, {}):
                row[key] = previous[identifier][key]
        entries.append(row)

    for source in ("sat", "3sat"):
        for tag, target, fn in (
            ("C01", "pseudo-boolean-sat", "sat_to_pb"),
            ("C04", "qubo-threshold", "sat_to_qubo"),
            ("C06", "finite-csp", "sat_to_csp"),
        ):
            add(tag + "-" + source, source, target, fn, source_id=source)
    add("C02", "pseudo-boolean-sat", "binary-ilp", "pb_to_ilp")
    add("C03", "binary-ilp", "pseudo-boolean-sat", "ilp_to_pb")
    add("C05", "qubo-threshold", "binary-ilp", "qubo_to_ilp")
    add("C07", "finite-csp", "binary-csp", "csp_to_binary")
    add("C08", "binary-csp", "finite-csp", "binary_to_csp")
    for source in ("finite-csp", "binary-csp"):
        for target in ("sat", "3sat"):
            add(
                "C09-" + source + "-" + target,
                source,
                target,
                "csp_to_cnf",
                source_id=source,
                width_three=target == "3sat",
            )
    if args.promote:
        report = json.loads(
            (ROOT / "results/family_constraints.json").read_text(encoding="utf-8")
        )
        counts = json.loads(
            (ROOT / "results/counting_examples.json").read_text(encoding="utf-8")
        )
        if not report["successful"] or not counts["successful"]:
            raise AssertionError("family and positive-count evidence must pass")
        for name, digest in report["sha256"].items():
            if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
                raise AssertionError("stale constraint evidence: " + name)
        counted = {r["variant"] for r in counts["records"]}
        for row in entries:
            if row.get("constraint_family"):
                if row["id"] not in counted:
                    raise AssertionError("missing positive counting evidence")
                row.update(
                    status="tested",
                    boundary_tests_passed=True,
                    counting_tests_passed=True,
                    positive_counting_passed=True,
                )
        current = set(data["frontier"]["implemented_problem_ids"])
        current.update(
            ("pseudo-boolean-sat", "qubo-threshold", "finite-csp", "binary-csp")
        )
        order = {r["id"]: int(r["rank"]) for r in catalog()}
        data["frontier"]["implemented_problem_ids"] = sorted(current, key=order.get)
    data["implementations"] = entries
    temporary = path.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)
    print(
        "Constraint variants:",
        sum(bool(r.get("constraint_family")) for r in entries),
        "promoted:",
        args.promote,
    )


if __name__ == "__main__":
    main()
