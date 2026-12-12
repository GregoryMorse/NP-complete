"""Register explicit K25 relations, including separate normalized color nodes."""

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main():
    path = ROOT / "reductions.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    original_order = {row["id"]: index for index, row in enumerate(data["implementations"])}
    prior = {r['id']: r for r in data['implementations'] if r.get('k25_family')}
    entries = [r for r in data["implementations"] if not r.get("k25_family")]

    def add(
        identifier, source, target, function, counting="bijective", factor=1, **options
    ):
        entry = dict(
            id=identifier,
            source=source,
            target=target,
            function=function,
            options=options,
            counting=counting,
            status="tested",
            direct=True,
            k25_family=True,
            witness_argument_recorded=True,
            boundary_tests_passed=True,
            counting_tests_passed=True,
            evidence="K25.md; tests/test_k25.py",
            optimality_status="explicit_baseline_not_global_optimum",
        )
        if counting == "constant_factor":
            entry.update(
                count_factor=factor,
                uniform_fiber_proved=True,
                count_equation=f"#target={factor}*#source",
                recovery=f"#source=#target/{factor}",
            )
        if function in ('numeric_to_ilp','sum_to_knapsack'):
            entry.update(semantic_verification=True,
                lean_components=['numeric-linear-pair-ordinary-witnesses'],
                evidence='K25.md; NUMERIC_ILP.md; tests/test_numeric_ilp.py; formal/verification.json',
                optimality_status='exact_native_semantics_and_fields_proved; projected_two_port_row_minimum_is_instance_scoped')
        if function=='sum_to_partition':
            entry.update(semantic_verification=True,
                lean_components=['production-positive-partition-policy'],
                evidence='K25.md; PARTITION_FORWARD.md; tests/test_partition_forward.py; formal/verification.json',
                optimality_status='typed_count_vector_polynomial_payload_and_binary_base_dominance; no_unrestricted_optimum',
                raw_orientation_recovery='#raw=(1 if destination.n=0 else 2)*#source; exact division',
                reference='unregistered sum_to_partition_reference freezes ternary tags and two anchors')
        old = prior.get(identifier, {})
        contract_keys=('source','target','function','options','counting','count_factor')
        if old and all(old.get(key)==entry.get(key) for key in contract_keys):
            for key in ('positive_fixture','positive_counting_passed','strict_fixture',
                        'strict_counting_passed','exact_comparison','parameter_formula_id','parameter_formula_file'):
                if key in old:
                    entry[key]=old[key]
        entries.append(entry)

    colors = (
        "graph-coloring",
        "3-coloring",
        "normalized-graph-coloring",
        "normalized-3-coloring",
    )
    verifiers = colors + (
        "maxsat",
        "weighted-partial-maxsat",
        "directed-hamiltonian-path",
        "undirected-hamiltonian-path",
        "st-directed-hamiltonian-path",
        "steiner-tree",
    )
    for source in verifiers:
        for target in ("sat", "3sat"):
            add(
                "K25-verifier-" + source + "-" + target,
                source,
                target,
                "domain_to_cnf",
                source_id=source,
                width_three=target == "3sat",
            )
    for source in ("sat", "3sat"):
        add(
            "K25-sum-" + source,
            source,
            "subset-sum",
            "sat_to_subset_sum",
            source_id=source,
        )
        add(
            "K25-dom-" + source,
            source,
            "dominating-set",
            "sat_to_dominating",
            source_id=source,
        )
        add("K25-cut-" + source, source, "max-cut", "sat_to_cut", source_id=source)
        for weighted in (False, True):
            add(
                "K25-maxsat-" + source + ("-weighted" if weighted else ""),
                source,
                "weighted-partial-maxsat" if weighted else "maxsat",
                "sat_to_maxsat",
                source_id=source,
                weighted=weighted,
            )
        for target in colors:
            raw = not target.startswith("normalized-")
            add(
                "K25-color-" + source + "-" + target,
                source,
                target,
                "sat_to_coloring",
                counting="constant_factor" if raw else "bijective",
                factor=6,
                source_id=source,
                target_id=target,
            )
    for source in ("subset-sum", "knapsack"):
        add(
            "K25-ilp-" + source,
            source,
            "binary-ilp",
            "numeric_to_ilp",
            source_id=source,
        )
    add("K25-sum-knapsack", "subset-sum", "knapsack", "sum_to_knapsack")
    add("K25-sum-partition", "subset-sum", "partition", "sum_to_partition")
    add("K25-partition-sum", "partition", "subset-sum", "partition_to_sum")
    add("K25-cut-ilp", "max-cut", "binary-ilp", "cut_to_ilp")
    add("K25-dom-cover", "dominating-set", "set-cover", "dominating_to_cover", compact=True)
    add("K25-exact-steiner", "exact-cover", "steiner-tree", "exact_to_steiner")
    add(
        "K25-dhc-st",
        "directed-hamiltonian-cycle",
        "st-directed-hamiltonian-path",
        "cycle_to_st_path",
    )
    add(
        "K25-st-dhc",
        "st-directed-hamiltonian-path",
        "directed-hamiltonian-cycle",
        "st_path_to_cycle",
    )
    add(
        "K25-dhc-dhp",
        "directed-hamiltonian-cycle",
        "directed-hamiltonian-path",
        "cycle_to_directed_path",
    )
    add(
        "K25-dhc-uhp",
        "directed-hamiltonian-cycle",
        "undirected-hamiltonian-path",
        "directed_cycle_to_undirected_path",
    )
    for prefix in ("", "normalized-"):
        add(
            "K25-color-inclusion-" + (prefix or "raw"),
            prefix + "3-coloring",
            prefix + "graph-coloring",
            "color_inclusion",
            target_id=prefix + "graph-coloring",
        )
    add(
        "H04F",
        "undirected-hamiltonian-cycle",
        "directed-hamiltonian-cycle",
        "undirected_to_directed_counted",
        counting="constant_factor",
        factor=2,
    )
    entries[-1].update(
        preferred_scenario="minimum_degree>=4; H07 is smaller or equal otherwise",
        comparison="K25.md; tests/test_k25.py",
    )
    # Preserve the priority of existing rows, including later family additions.
    entries.sort(key=lambda row: original_order.get(row["id"], len(original_order)))
    data["implementations"] = entries
    data["frontier"].update(
        implemented_k=max(25,data["frontier"].get("implemented_k",0)),
        finite_counting_checks_k=max(25,data["frontier"].get("finite_counting_checks_k",0)),
        ordinary_raw_k=12,
        exact_variant_k=max(25,data["frontier"].get("exact_variant_k",0)),
        count_recovery_k=max(25,data["frontier"].get("count_recovery_k",0)),
        next_problem=data["frontier"].get("next_problem","set-packing") if data["frontier"].get("implemented_k",0)>25 else "set-packing",
        gate_policy="both: all raw cells count-recoverable with proved uniform fibers; all explicit normalized-variant cells bijective",
    )
    existing_variants=[r for r in data.get("explicit_variant_nodes",[]) if r["raw_id"] not in ("graph-coloring","3-coloring")]
    data["explicit_variant_nodes"] = existing_variants + [
        dict(
            id="normalized-" + s,
            raw_id=s,
            witness="restricted-growth color sequence; quotient palette permutations",
        )
        for s in ("graph-coloring", "3-coloring")
    ]
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print("Registered", len(entries), "primitive variants")


if __name__ == "__main__":
    main()
