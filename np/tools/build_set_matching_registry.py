"""Admit the set/matching family only after hashed tests and positive counts."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.registry import catalog

PROBLEMS = (
    "set-packing",
    "x3c",
    "3-dimensional-matching",
    "perfect-3-dimensional-matching",
)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--promote", action="store_true")
    parser.add_argument("--certify-grid", action="store_true")
    args = parser.parse_args()
    if args.certify_grid and not args.promote:
        parser.error("--certify-grid requires --promote")
    path = ROOT / "reductions.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    previous = {
        r["id"]: r for r in data["implementations"] if r.get("set_matching_family")
    }
    entries = [r for r in data["implementations"] if not r.get("set_matching_family")]

    def add(identifier, source, target, function, **options):
        row = dict(
            id=identifier,
            source=source,
            target=target,
            function=function,
            options=options,
            counting="bijective",
            direct=True,
            set_matching_family=True,
            family="sets-and-matching",
            status="candidate",
            witness_argument_recorded=True,
            boundary_tests_passed=False,
            counting_tests_passed=False,
            evidence="SET_MATCHING.md; tests/test_set_matching.py; fixtures/set_matching.json",
            optimality_status="exact_local_accounting_not_global_literature_optimality",
        )
        for key in ("positive_fixture", "positive_counting_passed"):
            if key in previous.get(identifier, {}):
                row[key] = previous[identifier][key]
        entries.append(row)

    add("SM01", "set-packing", "independent-set", "packing_to_independent")
    add("SM02", "independent-set", "set-packing", "independent_to_packing")
    add("SM03", "x3c", "exact-cover", "x3c_to_exact")
    for target in ("sat", "3sat"):
        for encoding in ("auto", "direct", "counter"):
            add(
                "SM04-" + target + "-" + encoding,
                "x3c",
                target,
                "x3c_to_cnf",
                width_three=target == "3sat",
                encoding=encoding,
            )
    add("SM05", "perfect-3-dimensional-matching", "x3c", "perfect_matching_to_x3c")
    add(
        "SM06",
        "perfect-3-dimensional-matching",
        "3-dimensional-matching",
        "perfect_to_matching",
    )
    for source in ("3-dimensional-matching", "perfect-3-dimensional-matching"):
        add(
            "SM07-" + source,
            source,
            "set-packing",
            "matching_to_packing",
            source_id=source,
        )
    add("SM08", "x3c", "set-packing", "x3c_to_packing")
    for source in PROBLEMS:
        add(
            "SM09-" + source,
            source,
            "binary-ilp",
            "set_relation_to_ilp",
            source_id=source,
        )
    for source in ("1-in-3sat", "positive-1-in-3sat"):
        add(
            "SM10-" + source,
            source,
            "perfect-3-dimensional-matching",
            "exact_one_to_perfect_matching",
            source_id=source,
        )
    if args.promote:
        report = json.loads(
            (ROOT / "results/family_sets_matching.json").read_text(encoding="utf-8")
        )
        counts = json.loads(
            (ROOT / "results/counting_examples.json").read_text(encoding="utf-8")
        )
        if (
            not report["successful"]
            or report["tests_run"] < 11
            or not counts["successful"]
        ):
            raise AssertionError("family and mandatory counting evidence must pass")
        for name, digest in report["sha256"].items():
            if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
                raise AssertionError("stale set/matching evidence: " + name)
        counted = {r["variant"] for r in counts["records"]}
        for row in entries:
            if row.get("set_matching_family"):
                if row["id"] not in counted:
                    raise AssertionError("positive count example missing: " + row["id"])
                row.update(
                    status="tested",
                    boundary_tests_passed=True,
                    counting_tests_passed=True,
                    positive_counting_passed=True,
                )
        selected = set(data["frontier"]["implemented_problem_ids"]) | set(PROBLEMS)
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
                raise AssertionError(
                    "current complete positive/negative grid evidence required"
                )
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
        "Set/matching variants:",
        sum(bool(r.get("set_matching_family")) for r in entries),
        "promoted:",
        args.promote,
        "grid certified:",
        args.certify_grid,
    )


if __name__ == "__main__":
    main()
