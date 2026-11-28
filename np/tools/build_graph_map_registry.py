"""Register the graph-map/list wave, with proof and positive-count promotion."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.registry import catalog
from np.families.graph_maps import KINDS


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--promote", action="store_true")
    args = parser.parse_args()
    path = ROOT / "reductions.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    previous = {
        r["id"]: r for r in data["implementations"] if r.get("graph_map_family")
    }
    entries = [r for r in data["implementations"] if not r.get("graph_map_family")]

    def add(identifier, source, target, function, *, factor=False, **options):
        row = dict(
            id=identifier,
            source=source,
            target=target,
            function=function,
            options=options,
            counting="constant_factor" if factor else "bijective",
            direct=True,
            graph_map_family=True,
            family="graph-maps-and-lists",
            status="candidate",
            witness_argument_recorded=True,
            boundary_tests_passed=False,
            counting_tests_passed=False,
            evidence="GRAPH_MAPS.md; tests/test_graph_map_family.py; tests/test_graph_map_encodings.py; fixtures/graph_maps.json",
            optimality_status="recorded_exact_and_size_count_tradeoffs_not_global_optimality",
        )
        if factor:
            row.update(
                count_factor_kind="factorial_clique_order",
                count_factor_formula="factorial(k_clique)",
                uniform_fiber_proved=True,
                count_equation="#target=k_clique!*#source",
                factor_definition="k_clique=1 on empty-domain/table cases; otherwise n+number of noncomplete tables",
                recovery="#source=#target/factorial(k_clique)",
            )
        for key in (
            "positive_fixture",
            "strict_fixture",
            "exact_comparison",
            "positive_counting_passed",
            "strict_counting_passed",
        ):
            if key in previous.get(identifier, {}):
                row[key] = previous[identifier][key]
        entries.append(row)

    for source in ("sat", "3sat"):
        add(
            "GM01-" + source,
            source,
            "precoloring-extension-3",
            "sat_to_precoloring",
            source_id=source,
        )
    add("GM02", "precoloring-extension-3", "list-3-coloring", "precoloring_to_lists")
    add("GM03", "list-3-coloring", "precoloring-extension-3", "lists_to_precoloring")
    for source in ("list-3-coloring", "precoloring-extension-3"):
        add("GM04-" + source, source, "binary-csp", "lists_to_csp", source_id=source)
    for source in ("finite-csp", "binary-csp"):
        for target in KINDS:
            for factor in (False, True):
                add(
                    ("GM05F-" if factor else "GM05E-") + source + "-" + target,
                    source,
                    target,
                    "csp_to_compact_map" if factor else "csp_to_typed_map",
                    factor=factor,
                    source_id=source,
                    target_id=target,
                )
    for source in KINDS:
        add("GM06-" + source, source, "binary-csp", "graph_map_to_csp")
        for target in ("sat", "3sat"):
            for domain in (
                ("direct", "compact", "binary")
                if target == "sat"
                else ("compact", "binary")
            ):
                for relation in ("forbidden", "supports"):
                    add(
                        "GM07-" + source + "-" + target + "-" + domain + "-" + relation,
                        source,
                        target,
                        "graph_map_to_cnf",
                        width_three=target == "3sat",
                        domain_encoding=domain,
                        relation_encoding=relation,
                    )
    if args.promote:
        report = json.loads(
            (ROOT / "results/family_graph_maps.json").read_text(encoding="utf-8")
        )
        counts = json.loads(
            (ROOT / "results/counting_examples.json").read_text(encoding="utf-8")
        )
        if (
            not report["successful"]
            or report["tests_run"] < 17
            or not counts["successful"]
        ):
            raise AssertionError("graph family and mandatory counting must pass")
        for name, digest in report["sha256"].items():
            if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
                raise AssertionError("stale graph-map evidence: " + name)
        counted = {r["variant"] for r in counts["records"]}
        for row in entries:
            if row.get("graph_map_family"):
                if row["id"] not in counted:
                    raise AssertionError("missing positive count evidence")
                row.update(
                    status="tested",
                    boundary_tests_passed=True,
                    counting_tests_passed=True,
                    positive_counting_passed=True,
                )
                if row["counting"] != "bijective":
                    row["strict_counting_passed"] = True
        current = set(data["frontier"]["implemented_problem_ids"])
        current.update(("list-3-coloring", "precoloring-extension-3", *KINDS))
        order = {r["id"]: int(r["rank"]) for r in catalog()}
        data["frontier"]["implemented_problem_ids"] = sorted(current, key=order.get)
        conventions = data.setdefault("relation_conventions", {})
        for kind in KINDS:
            conventions[kind] = dict(
                pattern="G",
                host="H",
                directions="same explicit Boolean direction flag; either mode is supported",
                loops=False,
                count="full labeled mapping tuples, not image sets",
                exact_incoming_output="directed acyclic graphs",
                compact_recoverable_output="undirected clique patterns with factorial fibers",
                undirected_only_exact_incoming="separate restriction; not established by the DAG construction",
            )
    data["implementations"] = entries
    temporary = path.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)
    print(
        "Graph/list variants:",
        sum(bool(r.get("graph_map_family")) for r in entries),
        "promoted:",
        args.promote,
    )


if __name__ == "__main__":
    main()
