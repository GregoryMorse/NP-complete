"""Register Boolean family candidates; promote only with current count evidence."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.families.boolean import TRIPLE_KINDS
from np.registry import catalog


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--promote", action="store_true")
    args = parser.parse_args()
    path = ROOT / "reductions.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    previous = {r["id"]: r for r in data["implementations"] if r.get("boolean_family")}
    entries = [r for r in data["implementations"] if not r.get("boolean_family")]

    def add(identifier, source, target, function, *, factor=1, **options):
        entry = dict(
            id=identifier,
            source=source,
            target=target,
            function=function,
            options=options,
            counting="constant_factor" if factor != 1 else "bijective",
            status="candidate",
            direct=True,
            boolean_family=True,
            family="boolean",
            witness_argument_recorded=True,
            boundary_tests_passed=False,
            counting_tests_passed=False,
            evidence="BOOLEAN_FAMILY.md; tests/test_boolean_family.py; fixtures/boolean.json",
            optimality_status="explicit_family_construction_not_global_literature_optimality",
        )
        if factor != 1:
            entry.update(
                count_factor=factor,
                uniform_fiber_proved=True,
                count_equation=f"#target={factor}*#source",
                recovery=f"#source=#target/{factor}",
            )
        old = previous.get(identifier, {})
        for field in (
            "positive_fixture",
            "strict_fixture",
            "exact_comparison",
            "positive_counting_passed",
            "strict_counting_passed",
        ):
            if field in old:
                entry[field] = old[field]
        entries.append(entry)

    for source in TRIPLE_KINDS:
        for target in ("sat", "3sat"):
            add(
                "B01-" + source + "-" + target,
                source,
                target,
                "triple_to_cnf",
                width_three=target == "3sat",
            )
    for source in ("sat", "3sat"):
        add("B02-" + source, source, "1-in-3sat", "sat_to_exact_one", source_id=source)
        for normalized in (False, True):
            target = "normalized-nae-3sat" if normalized else "nae-3sat"
            add(
                "B03-" + source + "-" + target,
                source,
                target,
                "sat_to_nae",
                source_id=source,
                normalized=normalized,
                factor=1 if normalized else 2,
            )
        add("B08-" + source, source, "circuit-sat", "sat_to_circuit", source_id=source)
    add("B04-exact-positive", "1-in-3sat", "positive-1-in-3sat", "exact_one_positive")
    for source, target in (
        ("positive-1-in-3sat", "1-in-3sat"),
        ("positive-nae-3sat", "nae-3sat"),
        ("normalized-positive-nae-3sat", "normalized-nae-3sat"),
    ):
        add("B05-" + source, source, target, "triple_inclusion", target_id=target)
    for source in ("nae-3sat", "normalized-nae-3sat"):
        add(
            "B06-" + source,
            source,
            "normalized-positive-nae-3sat"
            if source.startswith("normalized-")
            else "positive-nae-3sat",
            "nae_positive",
        )
    for target in ("sat", "3sat"):
        add(
            "B07-" + target,
            "circuit-sat",
            target,
            "circuit_to_cnf",
            width_three=target == "3sat",
        )
    if args.promote:
        family = json.loads(
            (ROOT / "results/family_boolean.json").read_text(encoding="utf-8")
        )
        counts = json.loads(
            (ROOT / "results/counting_examples.json").read_text(encoding="utf-8")
        )
        if not family["successful"] or not counts["successful"]:
            raise AssertionError("family verification and primitive counting must pass")
        for name, digest in family["sha256"].items():
            if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
                raise AssertionError("stale Boolean evidence: " + name)
        counted = {r["variant"] for r in counts["records"]}
        for entry in entries:
            if not entry.get("boolean_family"):
                continue
            if entry["id"] not in counted:
                raise AssertionError("missing positive count audit")
            entry.update(
                status="tested",
                boundary_tests_passed=True,
                counting_tests_passed=True,
                positive_counting_passed=True,
            )
            if entry["counting"] != "bijective":
                entry["strict_counting_passed"] = True
        current = set(
            data["frontier"].get(
                "implemented_problem_ids",
                [r["id"] for r in catalog()[: data["frontier"]["implemented_k"]]],
            )
        )
        current.update(
            (
                "positive-1-in-3sat",
                "1-in-3sat",
                "nae-3sat",
                "positive-nae-3sat",
                "circuit-sat",
            )
        )
        order = {r["id"]: int(r["rank"]) for r in catalog()}
        data["frontier"]["implemented_problem_ids"] = sorted(current, key=order.get)
        data["frontier"]["implementation_order"] = (
            "family order; contiguous ranked prefix reported independently"
        )
        variants = data.get("explicit_variant_nodes", [])
        for raw in ("nae-3sat", "positive-nae-3sat"):
            if not any(r["id"] == "normalized-" + raw for r in variants):
                variants.append(
                    dict(
                        id="normalized-" + raw,
                        raw_id=raw,
                        witness="first declared variable false; empty universe has one witness",
                    )
                )
        data["explicit_variant_nodes"] = variants
    data["implementations"] = entries
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print(
        "Boolean variants:",
        sum(bool(r.get("boolean_family")) for r in entries),
        "promoted:",
        args.promote,
    )


if __name__ == "__main__":
    main()
