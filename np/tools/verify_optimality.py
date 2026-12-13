"""Run proof-checker tests and hash the bounded local optimality evidence."""
import hashlib
import io
import json
import sys
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.optimality.memory import limit_memory, peak_memory
from np.optimality.atlas import write_manifest
from np.optimality.exact import verify_certificate
from np.research.nae_reverse.terminal_uniform import prove_no_three


def main():
    memory = limit_memory(2000)
    stream = io.StringIO()
    started = time.monotonic()
    modules = ['np.tests.test_optimality','np.tests.test_optimality_families','np.tests.test_optimality_scope',
        'np.tests.test_component_recoding','np.tests.test_or5_optimality','np.tests.test_or_family',
        'np.tests.test_gadget_unfold','np.tests.test_or_recurrence','np.tests.test_hamiltonian_counting','np.tests.test_tsp_costs','np.tests.test_tsp','np.tests.test_subset_duality','np.tests.test_subset_ilp','np.tests.test_ilp_polarity','np.tests.test_checked_masks','np.tests.test_weighted_rows','np.tests.test_witness_cover','np.tests.test_functional_blocks','np.tests.test_arithmetic_circuits','np.tests.test_ilp_frontend','np.tests.test_cell_widths']
    modules.append('np.tests.test_seeded_rows')
    modules.append('np.tests.test_witness_width')
    modules.append('np.tests.test_paired_cover')
    modules.append('np.tests.test_deletion_choices')
    modules.extend(('np.tests.test_matching_choices', 'np.tests.test_matching_context',
                    'np.tests.test_matching_correlations'))
    modules.extend(('np.tests.test_positive_bank', 'np.tests.test_positive_bank_context'))
    modules.append('np.tests.test_terminal_orientation')
    modules.extend(('np.tests.test_layered_maps', 'np.tests.test_layered_maps_context'))
    modules.extend(('np.tests.test_color_path', 'np.tests.test_color_path_context'))
    modules.append('np.tests.test_color_terminal')
    modules.extend(('np.tests.test_subset_choices', 'np.tests.test_subset_choices_context',
                    'np.tests.test_clique_choices'))
    modules.extend(('np.tests.test_clause_tables', 'np.tests.test_clause_tables_context'))
    modules.extend(('np.tests.test_table_support', 'np.tests.test_table_support_context'))
    modules.extend(('np.tests.test_cover_tiles', 'np.tests.test_cover_tiles_context'))
    modules.extend(('np.tests.test_steiner_rank', 'np.tests.test_steiner_rank_context'))
    modules.extend(('np.tests.test_nae_fibers', 'np.tests.test_nae_fibers_context'))
    modules.append('np.tests.test_nae_width')
    modules.extend(('np.tests.test_nae_aliases', 'np.tests.test_nae_aliases_context'))
    modules.append('np.tests.test_parity_sum_context')
    modules.append('np.tests.test_parity_slices')
    modules.append('np.tests.test_word_programs')
    modules.append('np.tests.test_word_addition')
    modules.append('np.tests.test_numeric_ilp')
    modules.append('np.tests.test_linear_equality')
    modules.append('np.tests.test_sum_normalization')
    modules.append('np.tests.test_partition_forward')
    modules.append('np.tests.test_set_cover')
    modules.append('np.tests.test_k25')
    modules.append('np.tests.test_cut_division')
    modules.append('np.tests.test_partitions')
    modules.append('np.tests.test_formulas')
    modules.append('np.tests.test_formal_artifacts.FormalArtifactTests.'
                   'test_clique_numeric_route_frontier_retains_width_item_tradeoffs')
    modules.append('np.tests.test_formal_artifacts.FormalArtifactTests.'
                   'test_mixed_radix_route_size_and_orientation_contracts')
    modules.append('np.tests.test_formal_artifacts.FormalArtifactTests.'
                   'test_required_maxsat_clause_frontier')
    modules.append('np.tests.test_formal_artifacts.FormalArtifactTests.'
                   'test_terminal_hamiltonian_contracts')
    modules.append('np.tests.test_formal_artifacts.FormalArtifactTests.'
                   'test_optional_hamiltonian_fibers')
    modules.append('np.tests.test_formal_artifacts.FormalArtifactTests.'
                   'test_clique_mixed_portfolio_changes_the_winning_prefix')
    modules.append('np.tests.test_formal_artifacts.FormalArtifactTests.'
                   'test_one_hot_guards_make_short_walk_prefix_parsimonious')
    modules.append('np.tests.test_formal_artifacts.FormalArtifactTests.'
                   'test_complete_walk_rank_targets_are_exact_and_use_minimal_rank_fields')
    modules.append('np.tests.test_formal_artifacts.FormalArtifactTests.'
                   'test_complete_walk_payload_layouts_and_count_recovery')
    modules.append('np.tests.test_formal_artifacts.FormalArtifactTests.'
                   'test_ranked_fifteen_guarded_source_frontiers')
    modules.append('np.tests.test_formal_artifacts.FormalArtifactTests.'
                   'test_ranked_choice_fifteen_cnf_and_ilp_targets')
    modules.append('np.tests.test_formal_artifacts.FormalArtifactTests.'
                   'test_ranked_choice_fifteen_numeric_targets')
    modules.append('np.tests.test_formal_artifacts.FormalArtifactTests.'
                   'test_ranked_choice_fifteen_coloring_targets')
    modules.append('np.tests.test_formal_artifacts.FormalArtifactTests.'
                   'test_ranked_choice_fifteen_subset_targets')
    hamiltonian_tests = ['np.tests.test_hamiltonian.'+name for name in (
        'NativeGraphTests.test_all_small_graphs_against_permutations',
        'NativeGraphTests.test_witness_and_graph_boundaries',
        'HamiltonianReductionTests.test_reverse_encodings_both_domains_and_widths',
        'HamiltonianReductionTests.test_directed_to_undirected_bijection',
        'HamiltonianReductionTests.test_nonparsimonious_variants_have_unequal_counts',
        'HamiltonianReductionTests.test_reverse_graph_direction_factor_two_and_small_graph_exceptions')]
    hamiltonian_tests += ['np.tests.test_rubin.RubinTests.'+name for name in (
        'test_published_universal_vertex_gadget_and_native_paths_all_small_graphs',
        'test_fixed_root_attachments_preserve_exactly_the_admitted_endpoints')]
    suite = unittest.defaultTestLoader.loadTestsFromNames(modules+hamiltonian_tests)
    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    print(stream.getvalue())
    certificates = []
    for path in sorted((ROOT / 'results/optimality').rglob('*.json')):
        if path.name == 'verification.json':
            continue
        saved = json.loads(path.read_text(encoding='utf-8'))
        certificate = saved if saved.get('kind')=='witness_cover_trace_v1' else saved.get('certificate')
        if certificate and certificate['independently_proven']:
            verify_certificate(certificate)
            certificates.append(str(path.relative_to(ROOT/'results/optimality')).replace('\\','/'))
    uniform_bound = ROOT/'results/nae-terminal-uniform.json'
    assert json.loads(uniform_bound.read_bytes())['replay'] == prove_no_three()
    write_manifest()
    research_sources=['research/or5_optimality.json','research/or5_reencoding.py','research/component_recoding.py',
        'optimality/cnf_spectra.py','tests/test_or5_optimality.py',
        'research/or_family.py','research/or_family_cases.json','preprocessing/or_unfold.py',
        'tests/test_or_family.py','tests/test_gadget_unfold.py','research/isolation.py','testing/forest_cnf.py','tests/test_or_recurrence.py']
    research=dict(schema_version=4,successful=result.wasSuccessful(),scope='OR family, local count spectra and bounded counted gadget reversal',
        included_in_main_unittest_methods=True,unittest_modules=['np.tests.test_or5_optimality','np.tests.test_or_family','np.tests.test_gadget_unfold','np.tests.test_or_recurrence'],test_methods=22,
        or_family_max_tested_arity=8192,or_portfolio_max_recorded_arity=1025,gadget_three_bit_truth_tables=256,or6_exact_models=63,three_clause_signatures=1672,four_binary_formulas=6913340,exact_models=31,strict_models=62,
        memory=memory,peak_job_commit_bytes=peak_memory(),
        proof_scope='General OR-k N/L/M lower bounds, used/free support factorization, model ranks, the even-index step, full isolated OR4/OR6 simultaneous size minima, weighted tag reconstruction and matching small constructions are Lean checked. The actual signed-clause support/consistency bridge closes the unrestricted OR5 four-clause minimum and eight-occurrence lower bound, nine with a unit. Ordinary typed exact/strict OR5 witness maps and reusable free-bit/unit-elimination contracts are checked. All-arity recurrence costs/depth and the typed 2m+1 selector-CNF bijection/parameters are checked. The symbolic prime-divisor component/four-support proof closes the OR5 four-binary exclusion and full simultaneous exact/strict size minima. The retained-port OR4 decision minimum (5,2,6), generic minimal-core/autarky algebra, finite core checker/minimizer and signed-slot/two-active-helper core bounds are Lean checked. The full all-helper positive-uniform four-clause minimum is checked through monotone equal fibers and two-core full capacity. Private-unit per-fiber reconstruction, exact unit parameter partitions, two-world core capacity and weighted omitted costs now close retained exact/strict simultaneous size minima and both ordinary witness maps. Concrete structural private CNF allocation and independent raw-template OR4 compiler optimality are now Lean checked, with exact parameter sums, both ordinary-model inverse laws and one global strict division bit. Full recursive/isolated CNF allocation, the Python isolation checker, the semantic-recognizer frontend and remaining concrete adapters are not formally refined.',
        sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in research_sources})
    (ROOT/'results/research_verification.json').write_text(json.dumps(research,indent=2)+'\n',encoding='utf-8')
    files = list((ROOT/'optimality').glob('*.py')) + list((ROOT/'optimality').glob('*.md')) + [ROOT/'tests/test_optimality.py', ROOT/'tests/test_optimality_families.py',
            ROOT/'tools/verify_optimality.py', ROOT/'tools/run_optimality_examples.py',
            ROOT/'tools/run_boolean_optimality.py',ROOT/'families/boolean_gadgets.py',
            ROOT/'registry.py',ROOT/'reductions.py',ROOT/'model.py',ROOT/'reductions.json',
            ROOT/'optimality_atlas.json', ROOT/'OPTIMALITY.md',ROOT/'K50_CLOSURE.md',ROOT/'HUBS.md']
    files += [ROOT/'PROJECTED_ILP.md',ROOT/'UNIT_RHS.md',ROOT/'encodings/linear_equality.py',
              ROOT/'testing/linear_equality.py',ROOT/'tests/test_linear_equality.py',
              ROOT/'formal/check_linear_equality.py',ROOT/'formal/check_narrow_ilp.py',
              ROOT/'formal/unit_rhs_examples.json',ROOT/'formal/narrow_ilp_examples.json',
              ROOT/'fixtures/numeric/unit_rhs.json',ROOT/'tools/build_unit_rhs_fixtures.py']
    files += [ROOT/'research/partition_tags'/name for name in
              ('README.md','Superincreasing.lean','Superincreasing.json','verify_core.py','experiment.py','experiment.json')]
    files += [ROOT/'research/partition_tags'/name for name in
              ('PAYLOAD_PROOF.md','payload_certificate.py','payload_certificate.json',
               'partition_gadgets.py','partition_gadgets.json')]
    files += [ROOT/'PARTITION_FORWARD.md',ROOT/'encodings/partition_forward.py',ROOT/'testing/partition_forward.py',
              ROOT/'testing/zero_blocks.py',ROOT/'tests/test_partition_forward.py',ROOT/'formal/check_partition_forward.py']
    files += [ROOT/'SUM_NORMALIZATION.md',ROOT/'encodings/subset_sum.py',ROOT/'testing/sum_normalization.py',
              ROOT/'tests/test_sum_normalization.py',ROOT/'formal/check_sum_normalization.py',
              ROOT/'formal/sum_normalization_examples.json',ROOT/'fixtures/numeric/sum_normalization.json',
              ROOT/'tools/build_sum_normalization_fixtures.py',ROOT/'transforms/numeric.py',ROOT/'encodings/size_maps.py']
    files += [ROOT/'research/anchor_free_exact_one.md',ROOT/'research/or4_reencoding.md',ROOT/'research/or4_reencoding.py',ROOT/'tests/test_optimality_scope.py',ROOT/'research/or5_symbolic_proof.md',ROOT/'research/retained_or4_cores.md',ROOT/'research/or4_compiler_layout.md',ROOT/'research/hamiltonian_matrix_proof.md',ROOT/'research/hamiltonian_symmetry_proof.md',ROOT/'research/hamiltonian_split_proof.md',ROOT/'HAMILTONIAN.md']
    files += [ROOT/'rubin.py',ROOT/'tests/test_rubin.py',ROOT/'research/hamiltonian_path_attachment.md']
    files += [ROOT/'tests/test_witness_width.py', ROOT/'tests/test_formal_artifacts.py',
              ROOT/'research/witness_width/README.md', ROOT/'tests/test_paired_cover.py',
              ROOT/'research/paired_cover/README.md', ROOT/'tests/test_deletion_choices.py',
              ROOT/'research/deletion_choices/README.md', ROOT/'tests/test_matching_choices.py',
              ROOT/'tests/test_matching_context.py', ROOT/'research/matching_choices/README.md',
              ROOT/'tests/test_positive_bank.py', ROOT/'tests/test_positive_bank_context.py',
              ROOT/'research/positive_bank/README.md', ROOT/'research/positive_bank/TERMINALS.md',
              ROOT/'tests/test_terminal_orientation.py',
              ROOT/'tests/test_layered_maps.py', ROOT/'tests/test_layered_maps_context.py',
              ROOT/'research/layered_maps/README.md', ROOT/'tests/test_color_path.py',
              ROOT/'tests/test_color_path_context.py', ROOT/'research/color_path/README.md',
              ROOT/'tests/test_color_terminal.py', ROOT/'research/color_path/TERMINAL.md',
              ROOT/'tests/test_subset_choices.py', ROOT/'tests/test_subset_choices_context.py',
              ROOT/'research/subset_choices/README.md', ROOT/'tests/test_clique_choices.py',
              ROOT/'research/finite_tables/compiled/README.md', ROOT/'tests/test_clause_tables.py',
              ROOT/'tests/test_clause_tables_context.py', ROOT/'tests/test_table_support.py',
              ROOT/'tests/test_table_support_context.py', ROOT/'research/finite_tables/support/README.md',
              ROOT/'tests/test_cover_tiles.py', ROOT/'tests/test_cover_tiles_context.py',
              ROOT/'research/exact_cover_columns/tiles/README.md',
              ROOT/'tests/test_steiner_rank.py', ROOT/'tests/test_steiner_rank_context.py',
              ROOT/'research/steiner/rank/README.md',
              ROOT/'tests/test_nae_fibers.py', ROOT/'tests/test_nae_fibers_context.py',
              ROOT/'research/nae_reverse/fibers/README.md',
              ROOT/'tests/test_nae_aliases.py', ROOT/'tests/test_nae_aliases_context.py',
              ROOT/'research/nae_reverse/aliases/README.md',
              ROOT/'research/nae_reverse/width/README.md', ROOT/'tests/test_nae_width.py']
    files += [ROOT/'RESEARCH_RESULTS.md',ROOT/'PAPERS.md',ROOT/'research/ranked_choices/README.md',
              ROOT/'research/component_recoding.py',ROOT/'research/or4_optimality.py',ROOT/'research/or4_optimality.json',ROOT/'tests/test_component_recoding.py']
    files += [ROOT/p for p in research_sources]+[ROOT/'results/research_verification.json']
    files += [ROOT/'OR_FAMILY.md',ROOT/'GADGET_UNFOLDING.md',ROOT/'OR_RECURRENCE.md']
    files += [ROOT/'SUBSET_ILP.md',ROOT/'tests/test_subset_ilp.py',ROOT/'encodings/subset_policy.py',ROOT/'transforms/subset_ilp.py']
    files += [ROOT/'SUBSET_POLARITY.md',ROOT/'tests/test_ilp_polarity.py',ROOT/'encodings/ilp_polarity.py',
              ROOT/'fixtures/ilp_polarity.json',ROOT/'tools/add_polarity_fixtures.py',ROOT/'tools/build_classic_registry.py']
    files += [ROOT/'CHECKED_MASKS.md',ROOT/'ILP_COUNT_BOUNDS.md',ROOT/'encodings/subset_masks.py',
              ROOT/'graph_certificates.py',ROOT/'tests/test_checked_masks.py',
              ROOT/'research/polarity_followup/positive_greedy_counterexample.json']
    files += [ROOT/'ILP_CNF.md',ROOT/'encodings/weighted_rows.py',ROOT/'transforms/ilp_cnf.py',
              ROOT/'circuits.py',ROOT/'tests/test_weighted_rows.py',ROOT/'fixtures/weighted_rows.json',
              ROOT/'tools/add_weighted_row_fixtures.py']
    files += [ROOT/'ARITHMETIC_CIRCUITS.md',ROOT/'encodings/full_adder.py',ROOT/'tests/test_witness_cover.py',
              ROOT/'formal/full_adder_examples.json',ROOT/'formal/export_full_adder.py',
              ROOT/'encodings/functional.py',ROOT/'encodings/recipe_sizes.py',ROOT/'tsp_sizes.py',
              ROOT/'tools/build_routes.py',ROOT/'tests/test_tsp_cnf.py']
    files += [ROOT/'research/arithmetic_frontend/half_adder_search.py',
              ROOT/'research/arithmetic_frontend/half_adder_candidate.json']
    files += [ROOT/'encodings/cell_inputs.py',ROOT/'encodings/half_adder.py',
              ROOT/'tests/test_functional_blocks.py',ROOT/'testing/functional_blocks.py',
              ROOT/'formal/half_adder_examples.json',ROOT/'formal/export_half_adder.py',
              ROOT/'formal/catalogue_export.py',ROOT/'formal/check_catalogues.py',ROOT/'formal/check_blocks.py']
    files += [ROOT/'testing/arithmetic_circuits.py',ROOT/'fixtures/circuits/arithmetic_circuits.json',
              ROOT/'tests/test_arithmetic_circuits.py',ROOT/'tools/build_arithmetic_fixtures.py',
              ROOT/'formal/check_arithmetic_circuits.py']
    files += [ROOT/'testing/ilp_frontend.py',ROOT/'fixtures/circuits/ilp_frontend.json',
              ROOT/'tests/test_ilp_frontend.py',ROOT/'tools/build_ilp_frontend_fixtures.py',
              ROOT/'formal/check_ilp_frontend.py']
    files += [ROOT/'MODULAR_ILP.md',ROOT/'tests/test_word_addition.py']
    files += [ROOT/'NUMERIC_ILP.md',ROOT/'tests/test_numeric_ilp.py',ROOT/'testing/numeric_ilp.py',
              ROOT/'transforms/numeric.py',ROOT/'fixtures/numeric/ilp_bridges.json',ROOT/'tools/build_numeric_ilp_fixtures.py',
              ROOT/'tools/build_k25_registry.py',ROOT/'formal/check_numeric_ilp.py',ROOT/'formal/check_projected_ilp.py',
              ROOT/'formal/numeric_ilp_examples.json',ROOT/'formal/projected_ilp_examples.json']
    files += [ROOT/'research/word_addition'/name for name in
              ('Fixtures.lean','build_certificate.py','certificate.json','examples.json','verify.py','README.md')]
    files += [ROOT/'PROJECTED_WIDTH.md']
    files += [ROOT/'PARITY_SUM.md',ROOT/'encodings/sum_bit.py',ROOT/'encodings/cnf_slices.py',
              ROOT/'testing/parity_slices.py',ROOT/'tests/test_parity_slices.py',
              ROOT/'formal/check_parity_slices.py',ROOT/'formal/parity_examples.json',
              ROOT/'tools/build_parity_fixtures.py',ROOT/'fixtures/circuits/parity_slices.json',
              ROOT/'research/arithmetic_frontend/ParitySliceCapacity.lean']
    files += [ROOT/'WORD_ARITHMETIC.md',ROOT/'encodings/modular_words.py',ROOT/'testing/word_programs.py',
              ROOT/'tests/test_word_programs.py',ROOT/'tools/build_word_program_fixtures.py',
              ROOT/'formal/check_word_programs.py',ROOT/'formal/word_program_examples.json',
              ROOT/'fixtures/circuits/word_programs.json']
    files += [ROOT/'SEEDED_ARITHMETIC.md',ROOT/'encodings/weighted_words.py',ROOT/'testing/seeded_rows.py',
              ROOT/'tests/test_seeded_rows.py',ROOT/'tools/build_seeded_fixtures.py',
              ROOT/'formal/check_seeded_rows.py',ROOT/'formal/seeded_row_examples.json',
              ROOT/'fixtures/circuits/seeded_rows.json',ROOT/'research/arithmetic_frontend/parity_sum.py',
              ROOT/'research/arithmetic_frontend/parity_sum.json',ROOT/'tests/test_parity_sum_context.py']
    files += [ROOT/'testing/cell_widths.py',ROOT/'tests/test_cell_widths.py',ROOT/'formal/check_cell_widths.py',
              ROOT/'formal/cell_width_examples.json',ROOT/'tools/build_cell_width_examples.py',
              ROOT/'research/majority_closure/verify.py',ROOT/'research/majority_closure/README.md']
    files += [ROOT/'SUBSET_DUALITY.md',ROOT/'classic.py',ROOT/'classic_sizes.py',ROOT/'tests/test_subset_duality.py']
    files += [ROOT/'formal/verification.json',ROOT/'HAMILTONIAN_COSTS.md',ROOT/'tsp.py',ROOT/'formulas.py',
              ROOT/'tools/build_tsp_costs.py',ROOT/'tests/test_tsp_costs.py',ROOT/'tests/test_tsp.py']
    files += [ROOT/'graphs.py',ROOT/'hamiltonian.py',ROOT/'solvers.py',ROOT/'tests/test_hamiltonian.py']
    files += [ROOT/'counting_contracts.py',ROOT/'routing.py',ROOT/'verify.py',ROOT/'tests/test_hamiltonian_counting.py',
              ROOT/'tools/build_hamiltonian_counting.py',ROOT/'GRAPH_DELETION.md',ROOT/'SET_MATCHING.md',
              ROOT/'BOOLEAN_FAMILY.md',ROOT/'CLIQUE_PARTITIONS.md',ROOT/'LONG_WALKS.md',ROOT/'tests/test_partitions.py',
              ROOT/'results/family_partitions.json']
    for name in ('hamiltonian-arc-support-lean.json', 'hamiltonian-guarded-row-lean.json',
                 'hamiltonian-guarded-ports-lean.json', 'sat-hamiltonian-lean.json',
                 'sat-hamiltonian-routes-lean.json', 'sat-hamiltonian-suffixes-lean.json', 'hamiltonian-port-size-lean.json',
                 'hamiltonian-directed-paths-lean.json', 'hamiltonian-undirected-paths-lean.json',
                 'hamiltonian-cycle-destinations-lean.json', 'fixed-hamiltonian-path-cycle-lean.json',
                 'native-hamiltonian-paths-lean.json', 'hamiltonian-path-verifier-lean.json', 'long-walk-cnf-live-lean.json',
                 'long-walk-registered-routes-lean.json', 'long-walk-narrow-frontier-lean.json',
                 'complete-walk-rank-lean.json', 'complete-walk-knapsack-factor-lean.json',
                 'complete-walk-knapsack-payload-lean.json',
                 'ranked-fifteen-frontier-lean.json',
                 'ranked-choice-fifteen-lean.json',
                 'ranked-choice-fifteen-numeric-lean.json',
                 'ranked-choice-fifteen-coloring-lean.json',
                 'ranked-choice-fifteen-normalized-lean.json',
                 'ranked-choice-fifteen-subsets-lean.json', 'ranked-choice-fifteen-subset-frontier-lean.json',
                 'ranked-choice-fifteen-clique-frontier-lean.json',
                 'graph-deletion-numeric-routes-lean.json',
                 'graph-deletion-signed-routes-lean.json', 'graph-deletion-sat-source-lean.json',
                 'graph-deletion-registered-routes-lean.json', 'graph-deletion-cover-to-directed-lean.json',
                 'matching-registered-routes-lean.json', 'matching-ilp-lean.json', 'x3c-packing-lean.json',
                 'matching-sm10-lean.json', 'clique-partitions-lean.json', 'clique-partition-binary-cnf-lean.json',
                 'clique-partition-one-hot-lean.json', 'clique-partition-layout-comparison-lean.json',
                 'raw-coloring-cnf-lean.json', 'normalized-color-layout-lean.json',
                 'normalized-color-cnf-lean.json',
                 'sat-circuit-lean.json', 'circuit-cnf-lean.json',
                 'circuit-gate-minimum-lean.json',
                 'set-cover-ilp-lean.json', 'set-cover-sparse-count-lean.json', 'dominating-set-lean.json',
                 'coverage-promotion-routes.json', 'coverage-deletion-routes-lean.json',
                 'pseudo-boolean-routes-lean.json', 'pseudo-boolean-cardinality-one-lean.json',
                 'sat-ilp-routes-lean.json',
                 'quadratic-routes-lean.json', 'sat-qubo-lean.json', 'sat-qubo-normalization-lean.json',
                 'cut-routes-lean.json', 'sat-cut-lean.json', 'sat-cut-simple-lean.json',
                 'cut-odd-clique-lean.json',
                 'cut-guarded-routes-lean.json', 'maxsat-routes-lean.json', 'maxsat-cnf-outgoing-lean.json',
                 'maxsat-clause-frontier-lean.json',
                 'terminal-hamiltonian-lean.json', 'optional-hamiltonian-lean.json', 'witness-width-lean.json',
                 'paired-cover-lean.json', 'deletion-choices-lean.json', 'matching-choices-lean.json',
                 'matching-correlations-lean.json', 'positive-bank-lean.json', 'terminal-orientation-lean.json',
                 'layered-maps-lean.json', 'color-path-lean.json', 'color-terminal-lean.json',
                 'subset-choices-lean.json', 'clause-tables-lean.json', 'table-support-lean.json',
                 'cover-tiles-lean.json', 'steiner-rank-lean.json', 'nae-fibers-lean.json',
                 'nae-aliases-lean.json',
                 'tsp-sorted-tour-lean.json', 'tsp-tour-decoder-lean.json', 'tsp-arithmetic-lean.json',
                 'tsp-cycle-frontier-lean.json', 'tsp-degree-rows-lean.json', 'tsp-registered-routes-lean.json',
                 'tsp-exact-two-minima-lean.json', 'tsp-compact-cnf-lean.json', 'ranked-counted-routes-lean.json',
                 'shape-adapters-lean.json', 'clique-partition-numeric-frontier-lean.json',
                 'clique-partition-four-payload-lean.json',
                 'clique-partition-mixed-portfolio-lean.json', 'graph-deletion-mixed-portfolio-lean.json',
                 'sat-mixed-radix-lean.json',
                 'steiner-routes-lean.json', 'steiner-division-lean.json', 'steiner-cnf-outgoing-lean.json',
                 'steiner-path-frontier-lean.json',
                 'color-table-routes-lean.json', 'list-precolor-lean.json', 'sat-palette-lean.json', 'sat-palette-layout-lean.json',
                 'sat-palette-count-routes-lean.json', 'triple-routes-lean.json',
                 'triple-width-lean.json', 'triple-compact-lean.json', 'nae-reverse-routes-lean.json',
                 'nae-terminal-lean.json', 'nae-terminal-uniform.json', 'nae-width-lean.json',
                 'nae-positive-routes-lean.json', 'nae-positive-anchor-lean.json',
                 'exact-one-terminals-lean.json', 'exact-one-reverse-routes-lean.json',
                 'exact-one-positive-index-lean.json', 'exact-one-positive-minimum-lean.json',
                 'exact-one-positive-routes-lean.json'):
        focused = ROOT/'results'/name
        if focused.is_file():
            files.append(focused)
            evidence = json.loads(focused.read_text(encoding='utf-8'))
            files.extend(ROOT/p for p in evidence.get('sha256', {}))
    files += [ROOT/'tests/test_set_cover.py', ROOT/'tests/test_k25.py', ROOT/'K25.md', ROOT/'SAT_NAE.md',
              ROOT/'tests/test_cut_division.py', ROOT/'research/cuts/division.py',
              ROOT/'research/cuts/OddCliqueGap.lean', ROOT/'tests/test_formulas.py']
    files += [p for p in (ROOT/'results/optimality').rglob('*.json') if p.name != 'verification.json']
    report = dict(schema_version=1, successful=result.wasSuccessful(), tests_run=result.testsRun,
                  unittest_names=modules+hamiltonian_tests,focused_hamiltonian_methods=len(hamiltonian_tests),
                  failures=len(result.failures), errors=len(result.errors),
                  elapsed_seconds=time.monotonic()-started,
                  memory=memory, peak_job_commit_bytes=peak_memory(),
                  independently_replayed_certificates=certificates,
                  independently_replayed_uniform_bounds=[uniform_bound.relative_to(ROOT).as_posix()],
                  full_grid_global_optimality=False,
                  sha256={str(p.relative_to(ROOT)).replace('\\','/'):hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
                  log=stream.getvalue())
    (ROOT/'results/optimality/verification.json').write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k not in ('log','sha256')}, indent=2))
    return 0 if result.wasSuccessful() else 1


if __name__ == '__main__':
    raise SystemExit(main())
