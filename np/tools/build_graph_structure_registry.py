"""Admit clique partitions and long walks by hashed tests and count evidence."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.registry import catalog

IDS = ("vertex-clique-partition", "longest-path", "longest-cycle")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--promote", action="store_true")
    parser.add_argument("--certify-grid", action="store_true")
    args = parser.parse_args()
    if args.certify_grid and not args.promote:
        parser.error("grid certification requires promotion")
    path = ROOT / "reductions.json"
    data = json.loads(path.read_text(encoding="utf8"))
    previous = {
        r["id"]: r for r in data["implementations"] if r.get("graph_structure_wave")
    }
    entries = [r for r in data["implementations"] if not r.get("graph_structure_wave")]

    def add(identifier, source, target, function, family, **options):
        row = dict(
            id=identifier,
            source=source,
            target=target,
            function=function,
            options=options,
            counting="bijective",
            direct=True,
            graph_structure_wave=True,
            family=family,
            status="candidate",
            witness_argument_recorded=True,
            boundary_tests_passed=False,
            counting_tests_passed=False,
            optimality_status="recorded_scenario_frontiers_global_optimum_unproved",
            evidence="CLIQUE_PARTITIONS.md; LONG_WALKS.md; tests/test_partitions.py; tests/test_walks.py; fixtures/graph_structure.json",
        )
        for key in ("positive_fixture", "positive_counting_passed"):
            if key in previous.get(identifier, {}):
                row[key] = previous[identifier][key]
        entries.append(row)

    for source in ("sat", "3sat"):
        for mode in ("palette", "matching"):
            add(
                "CP01-" + source + "-" + mode,
                source,
                IDS[0],
                "sat_to_clique_partition",
                "clique-partitions",
                source_id=source,
                free_encoding=mode,
            )
            if mode == "matching":
                entries[-1]["preferred_positive_fixture"] = (
                    source + "/free-three-for-partitions"
                )
    for source in ("normalized-graph-coloring", "normalized-3-coloring"):
        add(
            "CP02-" + source,
            source,
            IDS[0],
            "normalized_coloring_to_partition",
            "clique-partitions",
            source_id=source,
        )
    add(
        "CP03",
        IDS[0],
        "normalized-graph-coloring",
        "clique_partition_to_coloring",
        "clique-partitions",
    )
    for target, modes in (
        ("sat", ("direct", "compact", "binary")),
        ("3sat", ("compact", "binary")),
    ):
        for mode in modes:
            add(
                "CP04-" + target + "-" + mode,
                IDS[0],
                target,
                "clique_partition_to_cnf",
                "clique-partitions",
                width_three=target == "3sat",
                domain_encoding=mode,
            )
    for cyclic in (False, True):
        target = "longest-cycle" if cyclic else "longest-path"
        source = (
            "undirected-hamiltonian-cycle" if cyclic else "undirected-hamiltonian-path"
        )
        add(
            "LW01-" + target,
            source,
            target,
            "hamiltonian_to_longest_walk",
            "long-walks",
            cyclic=cyclic,
        )
        for destination, modes in (
            ("sat", ("direct", "compact")),
            ("3sat", ("compact",)),
        ):
            for mode in modes:
                add(
                    "LW02-" + target + "-" + destination + "-" + mode,
                    target,
                    destination,
                    "longest_walk_to_cnf",
                    "long-walks",
                    width_three=destination == "3sat",
                    domain_encoding=mode,
                )
    if args.promote:
        counts = json.loads(
            (ROOT / "results/counting_examples.json").read_text(encoding="utf8")
        )
        if not counts["successful"]:
            raise AssertionError("positive counting audit must pass")
        for name, minimum in (("partitions", 15), ("walks", 11)):
            report = json.loads(
                (ROOT / "results" / ("family_" + name + ".json")).read_text(
                    encoding="utf8"
                )
            )
            if not report["successful"] or report["tests_run"] < minimum:
                raise AssertionError("family tests must pass")
            for filename, digest in report["sha256"].items():
                if hashlib.sha256((ROOT / filename).read_bytes()).hexdigest() != digest:
                    raise AssertionError("stale family evidence: " + filename)
        counted = {r["variant"] for r in counts["records"]}
        for row in entries:
            if row.get("graph_structure_wave"):
                if row["id"] not in counted:
                    raise AssertionError("positive fixture missing")
                row.update(
                    status="tested",
                    boundary_tests_passed=True,
                    counting_tests_passed=True,
                    positive_counting_passed=True,
                )
        selected = set(data["frontier"]["implemented_problem_ids"]) | set(IDS)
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
                (ROOT / "results/family_grid.json").read_text(encoding="utf8")
            )
            if (
                not grid["successful"]
                or grid["problem_count"] != len(selected)
                or grid["total_audits"] != 4 * len(selected) ** 2
            ):
                raise AssertionError("complete selected-family grid required")
            data["frontier"].update(
                finite_counting_checks_k=prefix,
                exact_variant_k=prefix,
                count_recovery_k=prefix,
                finite_family_counting_checks=len(selected),
            )
    data["implementations"] = entries
    temporary = path.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(data, indent=2) + "\n", encoding="utf8")
    temporary.replace(path)
    print(
        "Graph structure variants:",
        sum(bool(r.get("graph_structure_wave")) for r in entries),
        "promoted:",
        args.promote,
        "certified:",
        args.certify_grid,
    )


if __name__ == "__main__":
    main()
