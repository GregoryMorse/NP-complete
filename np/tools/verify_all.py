"""Run the suite and write reproducible evidence to np/results/verification.json."""

import hashlib
import io
import json
import platform
import sys
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))

from np import CNF, cnf_to_3cnf
from np.verify import audit
from np.registry import expansion_gate, registry
from np.routing import route_coverage
from np.optimality.memory import limit_memory, peak_memory
from np.tools.verify_family import FAMILIES, run_family


class EvidenceStream(io.StringIO):
    """Retain the exact test log while displaying progress during long audits."""

    def write(self, value):
        size = super().write(value)
        sys.stdout.write(value)
        sys.stdout.flush()
        return size


def _cases(suite):
    for child in suite:
        if isinstance(child, unittest.TestSuite):
            yield from _cases(child)
        else:
            yield child


def schedule(suite):
    """Place family evidence before integrity checks, preserving every test once."""
    cases = list(_cases(suite))
    ids = [case.id() for case in cases]
    if len(ids) != len(set(ids)):
        raise ValueError('duplicate tests in the discovered verification suite')
    groups = {family: [] for family in FAMILIES}
    remaining = []
    for case in cases:
        identifier = case.id().removeprefix('np.tests.')
        matches = []
        for family, spec in FAMILIES.items():
            modules = spec['test'] if isinstance(spec['test'], list) else [spec['test']]
            if any(identifier.startswith(m.removeprefix('np.tests.')+'.') for m in modules):
                matches.append(family)
        if len(matches) > 1:
            raise ValueError('test belongs to multiple family verification groups')
        (groups[matches[0]] if matches else remaining).append(case)
    flattened = [case.id() for group in (*groups.values(), remaining) for case in group]
    if sorted(flattened) != sorted(ids):
        raise AssertionError('verification scheduling lost or added tests')
    return groups, remaining


def combine_results(results):
    aggregate = unittest.TestResult()
    for result in results:
        aggregate.testsRun += result.testsRun
        for name in ('failures', 'errors', 'skipped', 'expectedFailures', 'unexpectedSuccesses'):
            getattr(aggregate, name).extend(getattr(result, name))
    return aggregate


def main() -> int:
    memory = limit_memory(2000)
    inventory_count=json.loads((ROOT/"inventory_summary.json").read_text(encoding="utf-8"))["source_records"]
    stream = EvidenceStream()
    suite = unittest.defaultTestLoader.discover(str(ROOT / "tests"))
    groups, remaining = schedule(suite)
    planned = sum(map(len, groups.values())) + len(remaining)
    if any(not group for group in groups.values()):
        raise AssertionError('a named family has no discovered tests')
    start = time.perf_counter()
    results = [run_family(family, suite=unittest.TestSuite(group), stream=stream)
               for family, group in groups.items()]
    results.append(unittest.TextTestRunner(stream=stream, verbosity=2).run(unittest.TestSuite(remaining)))
    result = combine_results(results)
    if result.testsRun != planned:
        raise AssertionError('verification did not execute the full discovered suite')
    duration = time.perf_counter() - start
    problem = CNF(4, ((1, 2, 3, 4),))
    files = sorted(
        p
        for p in ROOT.rglob("*.py")
        if not {"tmp", ".lake", "__pycache__"} & set(p.relative_to(ROOT).parts)
    ) + [ROOT.parent / "sat.py"]
    files += [
        ROOT / name
        for name in (
            "reductions.json",
            "catalog.csv",
            "ranked_catalog.csv",
            "parameters.json",
            "inventory.csv",
            "HAMILTONIAN.md",
            "PARAMETERS.md",
            "K4.md",
            "reduction_formulas.json",
            "REDUCTION_FORMULAS.md",
            "routes.json",
            "transfer_ledger.json",
            "COMPOSITION.md",
            "RUBIN_AUDIT.md",
            "TSP_SAT.md",
            "STRUCTURAL_SAT.md",
            "PARSIMONY_LIMITS.md",
            "CLASSIC.md",
            "TRANSFER_PRIORITIES.md",
            "LEAN_PLAN.md",
            "K50_CLOSURE.md",
            "ARITHMETIC_CIRCUITS.md",
            "HUBS.md",
            "SET_COVER.md",
            "PARSIMONY.md",
            "parsimony_audit.json",
            "parsimony_inventory.csv",
            "formal/verification.json",
            "formal/UPSTREAM_REVIEW.json",
        )
    ]
    files += [
        ROOT / name
        for name in (
            "K25.md",
            "BOOLEAN_FAMILY.md",
            "CONSTRAINT_FAMILY.md",
            "GRAPH_MAPS.md",
            "SET_MATCHING.md",
            "GRAPH_DELETION.md",
            "CLIQUE_PARTITIONS.md",
            "LONG_WALKS.md",
            "NATIVE_SEARCH.md",
            "FAMILIES.md",
            "family_inventory.json",
            "invalid_fixtures.json",
            "results/counting_examples.json",
            "results/family_boolean.json",
            "results/family_constraints.json",
            "results/family_graph_maps.json",
            "results/family_sets_matching.json",
            "results/family_deletions.json",
            "results/family_partitions.json",
            "results/family_walks.json",
            "results/family_grid.json",
        )
    ]
    files += sorted((ROOT / "fixtures").rglob("*.json"))
    files += [ROOT/"curated_inventory.json",ROOT/"inventory_summary.json",ROOT/"BOUNDED_ACCEPTANCE.md"]
    files += [ROOT / 'OPTIMALITY.md', ROOT / 'optimality_atlas.json', ROOT / 'HAMILTONIAN_COSTS.md', ROOT / 'SUBSET_DUALITY.md', ROOT / 'SUBSET_ILP.md', ROOT / 'SUBSET_POLARITY.md']
    files += [ROOT/'CHECKED_MASKS.md',ROOT/'ILP_COUNT_BOUNDS.md',ROOT/'research/polarity_followup/positive_greedy_counterexample.json']
    files += [ROOT/'ILP_CNF.md',ROOT/'PROJECTED_WIDTH.md',ROOT/'formal/cell_width_examples.json',
              ROOT/'SEEDED_ARITHMETIC.md',ROOT/'formal/seeded_row_examples.json',
              ROOT/'fixtures/circuits/seeded_rows.json',ROOT/'research/arithmetic_frontend/parity_sum.json']
    files += [ROOT/'PARITY_SUM.md',ROOT/'formal/parity_examples.json',
              ROOT/'research/arithmetic_frontend/ParitySliceCapacity.lean']
    files += [ROOT/'WORD_ARITHMETIC.md',ROOT/'formal/word_program_examples.json']
    files += sorted((ROOT / 'optimality').glob('*.md'))
    files += [ROOT/'research/or5_optimality.json',ROOT/'results/research_verification.json']
    files += [ROOT/'OR_FAMILY.md',ROOT/'GADGET_UNFOLDING.md',ROOT/'OR_RECURRENCE.md',ROOT/'research/or_family_cases.json']
    files += [ROOT/'RESEARCH_RESULTS.md',ROOT/'PAPERS.md',ROOT/'research/or4_optimality.json']
    files += [ROOT/'NUMERIC_ILP.md',ROOT/'fixtures/numeric/ilp_bridges.json',
              ROOT/'formal/numeric_ilp_examples.json',ROOT/'formal/projected_ilp_examples.json']
    files += [ROOT/'PROJECTED_ILP.md',ROOT/'UNIT_RHS.md',ROOT/'fixtures/numeric/unit_rhs.json',
              ROOT/'formal/unit_rhs_examples.json',ROOT/'formal/narrow_ilp_examples.json']
    files += [ROOT/'research/partition_tags'/name for name in
              ('README.md','Superincreasing.lean','Superincreasing.json','verify_core.py','experiment.py','experiment.json')]
    files += [ROOT/'research/partition_tags'/name for name in
              ('PAYLOAD_PROOF.md','payload_certificate.py','payload_certificate.json',
               'partition_gadgets.py','partition_gadgets.json')]
    files += [ROOT/'SUM_NORMALIZATION.md',ROOT/'formal/sum_normalization_examples.json']
    files += [ROOT/'research/anchor_free_exact_one.md', ROOT/'research/or4_reencoding.md']
    files += sorted((ROOT / 'results/optimality').rglob('*.json'))
    report = {
        "family_notes": "Family order is independent of rank; raw count recovery and explicit normalized bijections remain separate. Global optimality is not certified.",
        "schema_version": 1,
        "research_snapshot": "2026-11-05",
        "python": sys.version,
        "platform": platform.platform(),
        "tests_run": result.testsRun,
        "family_evidence_refreshed": list(groups),
        "family_test_methods": {family: len(group) for family, group in groups.items()},
        "remaining_test_methods": len(remaining),
        "each_discovered_test_executed_once": True,
        "failures": len(result.failures),
        "errors": len(result.errors),
        "successful": result.wasSuccessful(),
        "elapsed_seconds": duration,
        "memory": memory,
        "peak_job_commit_bytes": peak_memory(),
        "coverage": {
            "clique_partition_graph_and_bound_inputs": 8705,
            "clique_partition_full_polynomial_graphs": 1100,
            "clique_partition_tiny_outgoing_recipe_audits": 3078,
            "clique_partition_incoming_cnf_sources": 1119,
            "long_walk_graph_and_bound_inputs": 17410,
            "long_walk_spanning_inclusions": 2200,
            "long_walk_tiny_outgoing_recipe_audits": 4104,
            "long_walk_edgeless_index_orders_both_widths": 129,
            "deletion_native_graph_and_bound_inputs": 83763,
            "deletion_arc_graph_subset_oracle_configurations": 532181,
            "deletion_cardinality_recipe_cases": 416,
            "deletion_tiny_outgoing_recipe_audits": 10496,
            "deletion_incoming_cnf_domain_audits": 3452,
            "deletion_incoming_distinct_source_cases": 863,
            "indexed_packing_threshold_inputs": 2491,
            "independent_set_incidence_inputs": 513,
            "small_x3c_systems_six_cnf_presets": 1354,
            "rectangular_matching_threshold_inputs": 1585,
            "small_perfect_matching_instances": 259,
            "signed_exact_one_to_perfect_matching_inputs": 4488,
            "separate_full_target_matching_subset_oracles": 268,
            "deep_forced_cover_columns": 2000,
            "small_list_coloring_instances": 4233,
            "small_precoloring_instances": 549,
            "small_mapping_graph_pair_kind_instances": 15132,
            "matching_domain_vectors_with_forced_edge_supports": 689,
            "mapping_to_cnf_tiny_six_presets_both_widths": 16848,
            "constraint_cnf_fixture_cases": 1122,
            "pseudo_boolean_single_signed_row_relation_bound_cases": 837,
            "quadratic_small_coefficient_threshold_cases": 3800,
            "hidden_ternary_boolean_table_domain_restriction_cases": 6912,
            "set_cover_hitting_set_indexed_threshold_fixtures": 4335,
            "requested_first25_cells_explicitly_classified": 625,
            "classic_ilp_single_signed_rows_n_at_most_2_rhs_minus4_through4": 279,
            "classic_graph_threshold_fixtures_v_0_through_4": 1539,
            "classic_cnf_local_tuple_normalized_subsets_n_at_most_2": 522,
            "classic_cnf_local_tuple_full_3literal_clause_subsets": 256,
            "classic_indexed_exact_cover_systems_u_at_most_2_t_at_most_4": 377,
            "classic_all_ordered_cells_boundary_fixtures": 200,
            "linear_reason_partial_state_values_per_variable": 3,
            "normalized_formulas_n_0_through_2": 522,
            "raw_ordered_two_clause_formulas_n_2_width_0_through_2": 441,
            "raw_single_clauses_n_2_width_0_through_5": 1365,
            "seeded_solver_samples_n_at_most_8": 200,
            "seeded_interacting_reduction_samples_n_at_most_5": 120,
            "canonical_fixtures": 12,
            "all_pairs_implemented_k": registry()["frontier"]["implemented_k"],
            "hamiltonian_forward_normalized_n_at_most_2": 522,
            "hamiltonian_forward_normalized_n_3_at_most_3_clauses": 3304,
            "hamiltonian_forward_full_width_3_clause_subsets_with_boundary_variants": 768,
            "hamiltonian_forward_raw_single_clauses_n_2_width_at_most_4": 341,
            "directed_graphs_v_0_through_4": 4166,
            "undirected_graphs_v_0_through_5": 1100,
            "h07_and_native_undirected_permutation_graphs_v_0_through_6": 33868,
            "h06_and_h06d_normalized_n_at_most_2": 522,
            "h06_and_h06d_normalized_n_3_at_most_3_clauses": 3304,
            "h06_and_h06d_full_width_subsets_with_boundary_variants": 768,
            "h06_and_h06d_raw_two_variable_single_clauses_width_at_most_4": 341,
            "undirected_edge_contexts_and_selector_traces_complete_K4": 729,
            "recorded_parameter_map_variants": len(registry()["implementations"]),
            "main_catalog_source_records": inventory_count,
            "rubin_path_gadget_graphs_and_reference_dfs_graphs": 5266,
            "rubin_separator_count_counterexample": {
                "original": 2,
                "unweighted_skeleton": 1,
            },
            "route_records": len(
                __import__("np.routing", fromlist=["route_registry"]).route_registry()[
                    "routes"
                ]
            ),
            "k25_raw_count_recovery_cells": 625,
            "k25_exact_variant_cells": 625,
            "k25_endpoint_boundary_audits": 2500,
            "k25_or_boundary_helper_assignments": 216,
            "tsp_to_cnf_three_vertex_weight_budget_cases_both_targets": 1024,
            "tsp_to_cnf_four_vertex_binary_weight_budget_cases": 384,
            "tsp_arithmetic_max_tested_bit_width": 128,
            "structural_subtour_reason_paths_checked_against_all_K6_tours": 1200,
            "structural_obfuscated_host_expected_models": 120,
            "degree_auto_literal_minimization_orders": list(range(3, 33)),
            "sat_technique_directional_audit_cells": 182,
            "separate_ranked_queue_records": 100,
            "reverse_hc_cnf_full_truth_tables_v_at_most": 3,
            "reverse_dhc_cnf_dpll_and_permutation_graphs_v_4": 4096,
            "graph_arc_partial_states_complete_directed_triangle": 729,
            "tsp_three_vertex_2_bit_weights_4_bit_budgets": 1024,
            "ranked_problem_parameter_profiles": 100,
            "three_variable_full_width_clause_subsets": 256,
            "full_width_subsets_with_free_variable_or_empty_clause_variants": 768,
            "normalized_three_variable_formulas_at_most_three_clauses": 3304,
            "gadget_partial_contexts": 243,
            "np_source_inventory_records": inventory_count,
            "counting_and_adjacent_records": 144,
            "deterministic_sat_technique_records": 91,
            "proof_status": "finite evidence, not a general proof or optimality certificate",
        },
        "counterexample": [
            audit(cnf_to_3cnf(problem, parsimonious=value)).to_dict()
            for value in (False, True)
        ],
        "family_raw_coverage": __import__(
            "np.routing", fromlist=["family_coverage"]
        ).family_coverage(),
        "family_exact_coverage": __import__(
            "np.routing", fromlist=["family_coverage"]
        ).family_coverage(exact=True),
        "primitive_counting_evidence": json.loads(
            (ROOT / "results/counting_examples.json").read_text(encoding="utf-8")
        ),
        "parsimony_gate": expansion_gate(registry()["frontier"]["implemented_k"]),
        "next_square_routed_coverage": route_coverage(
            registry()["frontier"]["implemented_k"] + 1
        ),
        "sha256": {
            str(path.relative_to(ROOT.parent)).replace("\\", "/"): hashlib.sha256(
                path.read_bytes()
            ).hexdigest()
            for path in files
        },
        "test_log": stream.getvalue(),
    }
    output = ROOT / "results" / "verification.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Evidence written to {output}")
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
