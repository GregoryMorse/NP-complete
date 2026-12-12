"""Hashed-test and counted-fixture admission for the graph-deletion family."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.registry import catalog
from np.families.deletions import KINDS
from np.encodings.cardinality import ENCODINGS


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--promote", action="store_true")
    parser.add_argument("--certify-grid", action="store_true")
    args = parser.parse_args()
    if args.certify_grid and not args.promote:
        parser.error("--certify-grid requires --promote")
    path = ROOT / "reductions.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    previous = {r["id"]: r for r in data["implementations"] if r.get("deletion_family")}
    entries = [r for r in data["implementations"] if not r.get("deletion_family")]

    def add(identifier, source, target, function, *, counting="bijective", **options):
        row = dict(
            id=identifier,
            source=source,
            target=target,
            function=function,
            options=options,
            counting=counting,
            direct=True,
            deletion_family=True,
            family="graph-deletion",
            status="candidate",
            witness_argument_recorded=True,
            boundary_tests_passed=False,
            counting_tests_passed=False,
            evidence="GRAPH_DELETION.md; tests/test_deletion_native.py; tests/test_deletion_encodings.py; fixtures/deletions.json",
            optimality_status="tested_family_frontier_global_literature_optimum_unproved",
        )
        for key in ("positive_fixture", "positive_counting_passed", "strict_counting_passed"):
            if key in previous.get(identifier, {}):
                row[key] = previous[identifier][key]
        entries.append(row)
        return row

    add(
        "GD01",
        "vertex-cover",
        "directed-feedback-vertex-set",
        "cover_to_directed_deletion",
    )
    for kind in KINDS:
        add("GD02-" + kind, "3sat", kind, "threecnf_to_deletion", target_id=kind)
        for target in ("sat", "3sat"):
            for graph in ("cycles", "reachability"):
                for card in ENCODINGS:
                    add(
                        "GD03-" + kind + "-" + target + "-" + graph + "-" + card,
                        kind,
                        target,
                        "deletion_to_cnf",
                        width_three=target == "3sat",
                        cardinality_encoding=card,
                        graph_encoding=graph,
                    )
    kind = "directed-feedback-arc-set"
    divided = add("GD02F-" + kind, "3sat", kind, "threecnf_to_deletion",
                  counting="constant_factor", target_id=kind, arc_division=True)
    divided.update(
        count_factor_kind="arc_deletion_unused_variables",
        count_factor_formula="1 if z>0 else 2**A",
        uniform_fiber_proved=True,
        positive_fixture="3sat/positive-minimal",
        strict_fixture="3sat/free-three-for-partitions",
        exact_comparison="GD02-" + kind,
        evidence="GRAPH_DELETION.md; research/graph_deletion/DeletionSatDivision.lean; "
                 "tests/test_deletion_encodings.py",
    )
    for kind in ("feedback-vertex-set", "odd-cycle-transversal"):
        decision = add("GD02D-" + kind, "3sat", kind, "threecnf_to_deletion",
                       counting="decision_only", target_id=kind, fan_decision=True)
        decision.update(
            positive_fixture="3sat/positive-minimal",
            strict_fixture="3sat/free-three-for-partitions",
            exact_comparison="GD02-" + kind,
            evidence="GRAPH_DELETION.md; research/graph_deletion/DeletionSatFanDecision.lean; "
                     "tests/test_deletion_encodings.py",
        )
    if args.promote:
        report = json.loads(
            (ROOT / "results/family_deletions.json").read_text(encoding="utf-8")
        )
        counted = json.loads(
            (ROOT / "results/counting_examples.json").read_text(encoding="utf-8")
        )
        if (
            not report["successful"]
            or report["tests_run"] < 19
            or not counted["successful"]
        ):
            raise AssertionError(
                "family and mandatory positive counting evidence must pass"
            )
        for name, digest in report["sha256"].items():
            if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
                raise AssertionError("stale deletion evidence: " + name)
        passed = {r["variant"]: r for r in counted["records"]}
        for row in entries:
            if row.get("deletion_family"):
                if row["id"] not in passed:
                    raise AssertionError("positive counting example missing")
                if row["counting"] != "bijective":
                    strict = passed[row["id"]].get("strict", {})
                    if not strict or strict["target_count"] <= strict["source_count"]:
                        raise AssertionError("strict counting example missing")
                    row["strict_counting_passed"] = True
                row.update(
                    status="tested",
                    boundary_tests_passed=True,
                    counting_tests_passed=True,
                    positive_counting_passed=True,
                )
        selected = set(data["frontier"]["implemented_problem_ids"]) | set(KINDS)
        ranked = catalog()
        data["frontier"]["implemented_problem_ids"] = [
            r["id"] for r in ranked if r["id"] in selected
        ]
        prefix = 0
        for row in ranked:
            if row["id"] not in selected:
                break
            prefix += 1
        data["frontier"].update(
            implemented_k=prefix,
            next_problem=ranked[prefix]["id"] if prefix < len(ranked) else None,
        )
        if args.certify_grid:
            grid = json.loads(
                (ROOT / "results/family_grid.json").read_text(encoding="utf-8")
            )
            if (
                not grid["successful"]
                or grid["problem_count"] != len(selected)
                or grid["total_audits"] != 4 * len(selected) ** 2
            ):
                raise AssertionError("complete current positive/negative grid required")
            data["frontier"].update(
                finite_counting_checks_k=prefix,
                exact_variant_k=prefix,
                count_recovery_k=prefix,
            )
    data["implementations"] = entries
    temporary = path.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)
    print(
        "Deletion variants:",
        sum(bool(r.get("deletion_family")) for r in entries),
        "promoted:",
        args.promote,
        "grid certified:",
        args.certify_grid,
    )


if __name__ == "__main__":
    main()
