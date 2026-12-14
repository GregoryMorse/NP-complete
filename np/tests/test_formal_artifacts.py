"""Build evidence and broad-scope status reports must match actual artifacts."""
import csv
import hashlib
import json
import re
import unittest
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]


class FormalArtifactTests(unittest.TestCase):
    def test_adopted_source_and_license_match_the_reviewed_snapshot(self):
        review=json.loads((ROOT/'formal/UPSTREAM_REVIEW.json').read_text(encoding='utf-8'))
        self.assertEqual(review['commit'],'fc068f65d3c07d48539238f54afccd7c5da240fc')
        self.assertEqual(review['license']['spdx'],'Apache-2.0')
        license_path=ROOT/'formal'/review['license']['retained_copy']
        self.assertEqual(hashlib.sha256(license_path.read_bytes()).hexdigest(),review['license']['sha256'])
        for source in review['adopted']:
            path=ROOT/'formal'/source['retained_reference']
            self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(),source['upstream_sha256'])
            self.assertTrue(source['modified'] and source['copyright_header_retained'])

    def test_compiled_theorem_evidence_has_current_sources_and_no_extra_axioms(self):
        report=json.loads((ROOT/'formal/verification.json').read_text(encoding='utf-8'))
        self.assertTrue(report['successful'])
        expected=re.findall(r'^#print axioms (\S+)',(ROOT/'formal/NPFormal/AxiomAudit.lean').read_text(encoding='utf-8'),re.M)
        self.assertEqual(set(report['audited_declarations']),set(expected))
        self.assertEqual(len(expected),len(set(expected)))
        required={'NPFormal.FlatCompiler.reduction','NPFormal.FlatCompiler.output_parameters',
            'NPFormal.FiniteModels.compiled_count','NPFormal.EncodingBounds.witness_length',
            'NPFormal.EncodingBounds.compiled_polynomial_size','NPFormal.CoverChecker.check_sound',
            'NPFormal.CoverChecker.check_complete','NPFormal.TemplateBridge.all_helper_lower_bound',
            *('NPFormal.GlobalExamples.'+name+'AllHelpers' for name in ['orExactOne','xorExactOne','orNAE','xorNAE'])}
        self.assertTrue(required <= set(expected))
        self.assertEqual(report['cross_language_valuations'],10927)
        graph_incoming=report['graph_map_incoming_cross_language']
        graph_ordered=report['graph_map_ordered_cross_language']
        graph_reverse=report['graph_map_reverse_cross_language']
        graph_routes=report['graph_map_routes_cross_language']
        graph_cnf=report['graph_map_cnf_cross_language']
        binary_cnf=report['graph_map_binary_cnf_cross_language']
        support_cnf=report['graph_map_support_cnf_cross_language']
        subset_destinations=report['subset_destination_routes_cross_language']
        packing=report['set_packing_cross_language']
        sat_subsets=report['sat_independent_cross_language']
        indexed_cover=report['indexed_cover_cross_language']
        cover_frontends=report['exact_cover_frontend_cross_language']
        cover_routes=report['exact_cover_routes_cross_language']
        self.assertEqual(report['cross_language_total_valuations'],
            10848778+graph_incoming['source_worlds']+graph_incoming['compact_checked_tags']
            +graph_ordered['source_worlds']+graph_ordered['small_lean_worlds']
            +sum(group['source_worlds']+group['target_worlds']
                 for group in (graph_reverse,graph_routes,graph_cnf,binary_cnf,support_cnf,
                               subset_destinations,packing,sat_subsets,*indexed_cover.values(),
                               cover_frontends['cnf'],cover_frontends['compact_ilp'],cover_routes))
            +sum(cover_frontends['rectangular_column'][key] for key in ('source_units','target_worlds')))
        from np.formal.check_cover_routes import check_generation as check_generated_cover_routes
        cover_ids=check_generated_cover_routes(ROOT/'formal',set(expected))
        self.assertEqual(report['exact_cover_routes_proved'],cover_ids)
        self.assertEqual(cover_routes,dict(routes=28,profiles=127,source_worlds=463,target_worlds=1124,
            complete_profiles=90,forward_pairs=173,reverse_pairs=102,rejected_corruptions=2))
        self.assertEqual(cover_frontends,dict(
            cnf=dict(profiles=30468,source_worlds=498276,target_worlds=463326,forward=46200,reverse=45777,
                whole_solver_profiles=34),
            compact_ilp=dict(profiles=5058,source_worlds=74958,target_worlds=62222,forward=7575,reverse=7575,
                strict_savings=3503),
            rectangular_column=dict(profiles=45,source_units=293,target_worlds=9164,forward=293,reverse=74),
            sparse=dict(profiles=13,canonical_false=9,source_models=11)))
        self.assertTrue({'NPFormal.ExactCoverCNF.witnesses','NPFormal.ExactCoverCNF.emitted',
            'NPFormal.ExactCoverCNF.auto_total_counts','NPFormal.CompactCoverILP.dominates_reference',
            'NPFormal.OneHotProductCNF.witnesses','NPFormal.OneHotProductThreshold.exists_improvement',
            'NPFormal.SparseCover.live_bound','NPFormal.SparseCover.false_sat_minimum',
            'NPFormal.SparseCover.preflight_refines','NPFormal.SparseCover.cnf_emitted',
            'NPFormal.SparseCover.ilp_emitted','NPFormal.SparseCover.ilp_payload_bound',
            'NPFormal.UniformThreeCover.sat','NPFormal.UniformThreeCover.three'}<=set(expected))
        self.assertEqual(report['partition_payload_cross_language'],
            dict(spectrum_profiles=64,unit_profiles=16,source_witness_tags=48,
                 target_worlds=544,inverse_pairs_each_direction=48,decision_conventions=2))
        self.assertEqual(report['sat_subset_sum_cross_language'],
            dict(profiles=492,complete_profiles=483,source_complete_only=7,cost_only=2,
                 source_worlds=1955,target_worlds=34299,forward_inverse_pairs=878,
                 reverse_inverse_pairs=872,three_sat_profiles=474))
        self.assertTrue({'NPFormal.PartitionPayload.registered_free_minimum',
            'NPFormal.PartitionPayload.normalized_strict_minimum',
            'NPFormal.SatSubsetSum.reduction','NPFormal.SatSubsetSum.polynomial_payload'}<=set(expected))
        from np.formal.check_numeric_routes import check_generation as check_generated_routes
        self.assertEqual(report['numeric_routes_proved'],check_generated_routes(ROOT/'formal',set(expected)))
        self.assertEqual(report['numeric_routes_cross_language'],
            dict(routes=17,profiles=51,source_worlds=154,target_worlds=438,complete_profiles=49,
                 forward_pairs=62,reverse_pairs=56,rejected_corruptions=1))
        from np.formal.check_graph_routes import check_generation as check_generated_graph_routes
        self.assertEqual(report['graph_routes_proved'],check_generated_graph_routes(ROOT/'formal',set(expected)))
        self.assertEqual(report['graph_routes_cross_language'],
            dict(routes=6,composed_traversal_paths=3,profiles=54,source_worlds=576,target_worlds=34,
                 complete_profiles=28,forward_pairs=28,strict_profiles=4,rejected_corruptions=2))
        from np.formal.check_csp_routes import check_generation as check_generated_csp_routes
        self.assertEqual(report['csp_routes_proved'],check_generated_csp_routes(ROOT/'formal',set(expected)))
        self.assertEqual(report['csp_typed_primitives'],
            ['C06-sat','C06-3sat','C07','C08','C09-finite-csp-sat','C09-finite-csp-3sat',
             'C09-binary-csp-sat','C09-binary-csp-3sat'])
        self.assertEqual(report['csp_routes_cross_language'],
            dict(routes=20,profiles=84,source_worlds=378,target_worlds=1686,
                 complete_profiles=74,forward_pairs=68,reverse_pairs=56,rejected_corruptions=2))
        self.assertEqual(report['csp_table_cross_language'],dict(
            prefix=dict(profiles=1901,source_worlds=9676,target_worlds=102276,inverse_pairs=8044),
            hidden=dict(profiles=264,source_worlds=2093,target_worlds=8405,inverse_pairs=1032),
            reverse=dict(profiles=608,source_worlds=4474,inverse_pairs=2218,cnf_models=2218,
                         complete_target_profiles=280,exhaustive_target_worlds=525128,
                         cross_language_full_target_profiles=280,cross_language_target_worlds=525128),
            one_hidden_or=dict(profiles=27,source_worlds=1533,target_worlds=21516,inverse_pairs=3012)))
        self.assertTrue({'NPFormal.FirstTrueStar.uniform_arbitrary_tuples',
            'NPFormal.FirstTrueStar.decision_arbitrary_tuples','NPFormal.FirstTrueStar.cloned_tuple_count',
            'NPFormal.OneHotBounds.pairwise_optimal','NPFormal.CSPCNFCosts.output_source_parameters',
            'NPFormal.OrderedHidden.reduction','NPFormal.HiddenAccounting.output_payload',
            'NPFormal.CSPPrefixNormal.output_normalized','NPFormal.HiddenTableLayout.emitted_normalized'}<=set(expected))
        from np.formal.check_subset_cardinality import check_generation as check_generated_subset_routes
        from np.formal.generate_subset_routes import SUBSET_STEPS
        self.assertEqual(report['subset_routes_proved'], check_generated_subset_routes(ROOT/'formal',set(expected)))
        self.assertEqual(report['subset_cnf_typed_primitives'],list(SUBSET_STEPS))
        self.assertEqual(report['subset_routes_cross_language'],
            dict(routes=15,profiles=90,source_worlds=270,target_worlds=410,complete_profiles=75,
                 forward_pairs=120,reverse_pairs=85,rejected_corruptions=2))
        self.assertEqual(report['subset_cnf_cross_language'],
            dict(profiles=1551,tested_variants=3102,source_worlds=22911,target_worlds=7104,
                 forward_pairs=6021,reverse_pairs=3639,complete_profiles=921,
                 smaller_positive=12,smaller_negative=213))
        self.assertTrue({'NPFormal.ResolvedSubsetCardinality.parameters',
            'NPFormal.ResolvedSubsetCardinality.extreme_minimum',
            'NPFormal.ResolvedSubsetCardinality.strictly_smaller',
            'NPFormal.MemoizedPrograms.cachedWitnesses'} <= set(expected))
        from np.formal.check_subset_destinations import check_generation as check_generated_destinations
        from np.formal.generate_subset_destinations import INCOMING_STEPS
        ids = check_generated_destinations(ROOT/'formal',set(expected))
        self.assertEqual(report['subset_destination_routes_proved'],ids)
        self.assertEqual(report['subset_destination_typed_primitives'],list(INCOMING_STEPS))
        self.assertEqual(subset_destinations,dict(routes=64,profiles=322,source_worlds=1512,target_worlds=2454,
            complete_profiles=233,forward_pairs=400,reverse_pairs=226,rejected_corruptions=2))
        self.assertEqual(packing,dict(primitives=2,profiles=654,source_worlds=4485,target_worlds=4485,
            complete_profiles=654,forward_pairs=1873,reverse_pairs=1873,rejected_corruptions=2))
        self.assertEqual(sat_subsets,dict(profiles=760,source_worlds=5444,target_worlds=151317,
            forward=3484,reverse=2020))
        self.assertTrue({'NPFormal.SatIndependentSet.count_eq','NPFormal.SatIndependentSet.expected_closed',
            'NPFormal.SetPackingBridge.incidence_parameters','NPFormal.SetPackingBridge.triangle_free_minimum',
            'NPFormal.SetPackingBridge.fixed_rows_intersection_edges','NPFormal.SetPackingBridge.fixed_rows_packing_minimum',
            'NPFormal.OrCubeBounds.uniform_size_optimum'} <= set(expected))
        from np.formal.check_csp_graph_maps import check_generation as check_generated_map_routes, check_factorial_adapters
        from np.formal.generate_graph_map_routes import MAP_STEPS
        self.assertEqual(report['graph_map_routes_proved'],check_generated_map_routes(ROOT/'formal',set(expected)))
        self.assertEqual(report['graph_map_typed_primitives'],list(MAP_STEPS))
        self.assertEqual(report['graph_map_factorial_primitives'],check_factorial_adapters(set(expected)))
        from np.formal.check_csp_graph_maps import MODES
        from np.formal.check_graph_map_cnf import check_adapters
        self.assertEqual(report['graph_map_cnf_primitives'],check_adapters(MODES,set(expected)))
        self.assertEqual(graph_cnf,dict(primitives=9,profiles=585,source_worlds=1791,target_worlds=6738,
            complete_profiles=567,forward_pairs=711,reverse_pairs=651,rejected_corruptions=2))
        self.assertEqual(binary_cnf,dict(primitives=12,profiles=816,source_worlds=7188,target_worlds=4304,
            complete_profiles=765,forward_pairs=952,reverse_pairs=839,rejected_corruptions=2))
        self.assertEqual(support_cnf,dict(primitives=9,profiles=621,source_worlds=5715,target_worlds=6626,
            complete_profiles=563,forward_pairs=771,reverse_pairs=616,rejected_corruptions=2))
        self.assertTrue({'NPFormal.BinaryPlanSizes.source_vector','NPFormal.BinaryPlanRows.selected_not_strictly_dominated',
            'NPFormal.GraphMapOneHotSupportSizes.parameters','NPFormal.MatchingPairCNF.relabel_minimum'} <= set(expected))
        self.assertEqual(report['graph_map_factorial_sizes_cross_language'],dict(profiles=587,adapters=1977,
            false_profiles=5,positive_removed_profiles=576,generic_host_edges=22339))
        self.assertEqual(graph_incoming,dict(profiles=267,registered_variants_checked=1650,source_worlds=2101,
            exact_models=1037,compact_checked_tags=24466,native_complete_compact_profiles=265,
            strict_smaller_vertex_profiles=260,positive_strict_profiles=260,compact_more_host_edges=1,
            compact_no_larger_graph_counts=259))
        self.assertEqual(graph_ordered,dict(profiles=587,adapters=1977,source_worlds=18630,exact_pairs=6306,
            small_lean_worlds=24,strict_size_profiles=1926,zero_model_adapters=357))
        self.assertTrue({'NPFormal.OrderedGraphMap.finite','NPFormal.OrderedGraphMap.binary',
            'NPFormal.OrderedGraphSizes.closed_active_vector','NPFormal.OrderedGraphSizes.emitted_small',
            'NPFormal.OrderedGraphSizes.layout_minimum','NPFormal.OrderedGraphSizes.factorial_vertex_savings'} <= set(expected))
        self.assertEqual(graph_reverse,dict(profiles=180,source_worlds=426,target_worlds=426,
            complete_profiles=180,forward_pairs=180,reverse_pairs=180,rejected_corruptions=2,primitives=3))
        self.assertEqual(graph_routes,dict(routes=51,profiles=288,source_worlds=1269,target_worlds=2667,
            complete_profiles=204,forward_pairs=354,reverse_pairs=150,rejected_corruptions=2))
        self.assertTrue({'NPFormal.ReductionRoute.counted','NPFormal.ReductionRoute.recover',
            'NPFormal.NumericRoutes.sat_raw_partition_division'}<=set(expected))
        self.assertEqual(report['path_cycle_cross_language'],
            dict(profiles=90,source_worlds=4020,target_worlds=43656,witness_pairs=149,false_profiles=26))
        self.assertEqual(report['selected_path_cycle_cross_language'],
            dict(report['path_cycle_cross_language'],smaller_profiles=57,smaller_positive_profiles=37))
        self.assertEqual(report['decision_prefix_cross_language'],
            dict(profiles=1373,source_worlds=5519,target_worlds_each_variant=18895,
                 positive_exact=1369,positive_strict_increase=1278,false_profiles=4,
                 nonuniform_fiber_profiles=1238,or4_counts=[15,15,24]))
        self.assertTrue({'NPFormal.PathCycleSemantics.reduction','NPFormal.PathCycleSemantics.parameters',
            'NPFormal.PathCycleSemantics.directed_full','NPFormal.PathCycleSemantics.undirected_full',
            'NPFormal.PathCycleSemantics.strict_factor_excluded','NPFormal.DecisionPrefix.reduction',
            'NPFormal.DecisionPrefix.parameters','NPFormal.DecisionPrefix.no_uniform_factor_example',
            'NPFormal.NumericRouteBounds.sat_partition_polynomial_payload',
            'NPFormal.RadixOrder.minimum','NPFormal.RadixWidths.shared_minimum'}<=set(expected))
        self.assertEqual(report['numeric_promotion'],dict(modules=32,functional_declarations=392,
            inductive_declarations=4,import_only_translation_checked=True))
        from np.formal.check_partition_forward import check_promotion
        self.assertEqual(check_promotion(ROOT/'formal',report['audited_declarations']),report['numeric_promotion'])
        forward=report['partition_forward_cross_language']
        self.assertEqual((forward['source_profiles'],forward['source_worlds'],forward['target_worlds']),(838,57796,529610))
        self.assertEqual(len(forward['rejected_corruptions']),46)
        self.assertEqual(forward['portfolio']['production_portfolio_profiles'],823)
        self.assertEqual(forward['portfolio']['production_strict_base_savings'],2)
        self.assertTrue({'NPFormal.PartitionForward.reduction','NPFormal.PartitionForward.raw_division',
            'NPFormal.ForwardCosts.polynomial_payload','NPFormal.CountedSpan.Span',
            'NPFormal.FreeThreeFrontier.frontier_cover','NPFormal.ZeroLayout.Pattern.zero'}<=set(expected))
        self.assertEqual(report['sum_normalization_cross_language'],dict(profiles=1104,source_worlds=21285,
            target_worlds=6712,source_inverses=1250,target_inverses=1250,phase_inverses=1604,
            positive_profiles=540,zero_profiles=564,empty_profiles=21,strict_raw_controls=376,
            strict_payload_improvements=137,positive_payload_improvements=46,resolved_profiles=292,
            zero_free_profiles=89,padded_profiles=54,wide_profiles=126,
            partition_reference=424,partition_packed=424,sum_packed=256,invalid_profiles=26))
        self.assertEqual(len(report['sum_normalization_rejected_corruptions']),23)
        self.assertTrue({'NPFormal.PartitionCore.phaseWitnesses','NPFormal.PartitionSum.count_eq',
            'NPFormal.UnsignedFields.minimum','NPFormal.SumResolve.resolved_optimum',
            'NPFormal.SumResolve.idempotent','NPFormal.PartitionPacked.reference_dominance',
            'NPFormal.PartitionPacked.parameters','NPFormal.PartitionPacked.fields_minimum'}<=set(expected))
        self.assertEqual(report['unit_rhs_cross_language'],dict(profiles=2542,source_valuations=20020,
            target_valuations=60060,source_inverses=5424,target_inverses=5424,positive_profiles=1572,
            zero_profiles=970,zero_variables=16,negative_targets=882,zero_targets=440,
            signed_profiles=1626,wide_profiles=84,subset_profiles=436,
            strict_positive_profiles=786,strict_zero_profiles=485))
        self.assertEqual(len(report['unit_rhs_rejected_corruptions']),22)
        self.assertEqual(report['narrow_ilp_cross_language'],dict(profiles=9,boundary_worlds=36,
            target_valuations=4088,source_inverses=1022,target_inverses=1022,exact_profiles=1,strict_profiles=8))
        self.assertEqual(len(report['narrow_ilp_rejected_corruptions']),13)
        self.assertTrue({'NPFormal.ProjectedILPFrontier.decision_complete',
            'NPFormal.ProjectedILPFrontier.counted_complete','NPFormal.ProjectedILPFrontier.strict_complete',
            'NPFormal.UnitRHSEquality.sumReduction','NPFormal.UnitRHSStrict.sum_count',
            'NPFormal.ILPFreeBit.count_division'}<=set(expected))
        self.assertEqual(report['numeric_ilp_cross_language'],dict(profiles=1835,source_valuations=8456,
            target_valuations=8456,source_inverses=2515,target_inverses=2515,positive_profiles=1148,
            zero_profiles=687,zero_variable_profiles=14,zero_item_profiles=868,padded_profiles=36,
            wide_profiles=54,cases=1617))
        self.assertEqual(len(report['numeric_ilp_rejected_corruptions']),23)
        self.assertEqual(report['projected_ilp_cross_language'],dict(profiles=5,boundary_worlds=20,
            target_valuations=124,source_inverses=62,target_inverses=62,exact_profiles=1,
            strict_profiles=4,strict_total_models=60))
        self.assertEqual(len(report['projected_ilp_rejected_corruptions']),12)
        self.assertTrue({'NPFormal.NumericILP.sumReduction','NPFormal.NumericILP.knapsackReduction',
            'NPFormal.NumericILP.sumToKnapsackReduction','NPFormal.NumericILP.sum_payload_bound',
            'NPFormal.NumericILP.knapsack_payload_bound','NPFormal.ProjectedILP.signed_matrix_rows_minimum',
            'NPFormal.ProjectedILP.strict_private_minimum','NPFormal.ProjectedILP.xor_model_count'}<=set(expected))
        self.assertEqual(report['word_programs_cross_language'],{
            'word':dict(profiles=2108,source_valuations=5012,target_valuations=331566,source_inverses=3675,
                target_inverses=3675,native_models=3675,complete_profiles=1917,model_set_profiles=191,
                zero_width_profiles=44,zero_source_profiles=360,constant_profiles=1594,
                overflowing_source_worlds=1490,cases=1054,positive_strict_pairs=548,zero_strict_pairs=506),
            'row':dict(profiles=3476,source_valuations=8270,target_valuations=307990,source_inverses=9888,
                target_inverses=9888,native_models=9888,complete_profiles=3088,model_set_profiles=388,
                zero_width_profiles=428,zero_source_profiles=722,constant_profiles=3476,
                overflowing_source_worlds=1414,cases=1738,positive_strict_pairs=1535,zero_strict_pairs=203)})
        self.assertEqual(report['word_programs_rejected_corruptions'],300)
        self.assertEqual(report['two_bit_addition']['certificate'],dict(nodes=119,negative_leaves=60,complete_catalogue_rows=379,clause_count_bound=None))
        self.assertEqual(report['two_bit_addition']['native']['source_inverse_pairs'],48)
        self.assertEqual(report['two_bit_addition']['native']['target_inverse_pairs'],48)
        self.assertEqual(report['two_bit_addition']['rejected_corruptions'],8)
        self.assertEqual(report['two_bit_addition']['native_rejected_corruptions'],8)
        self.assertTrue({'NPFormal.ModularILP.count_eq','NPFormal.ModularILP.reference_dominance',
            'NPFormal.ModularILP.width_eq','NPFormal.ModularILPCosts.grouped_parameters',
            'NPFormal.TwoBitAddition.decision_helper_lower','NPFormal.TwoBitAddition.counted_helper_lower',
            'NPFormal.ProjectedCatalogue.decision_valid'}<=set(expected))
        self.assertTrue({'NPFormal.ModularWords.modular','NPFormal.ModularWords.reference_savings',
            'NPFormal.WeightedAccumulator.full_compile','NPFormal.AccumulatorRows.modular_le_full',
            'NPFormal.AccumulatorRows.strict_count_eq','NPFormal.GuardedPrograms.sourceConstraints_valid'}<=set(expected))
        self.assertEqual(report['parity_slices_cross_language'],{
            'census':dict(profiles=256,closed_profiles=67,maximum_profiles=6),
            'canonical':dict(profiles=2,source_valuations=16,target_valuations=96,
                source_inverses=24,target_inverses=24,native_models=24,
                constant_profiles=0,zero_source_profiles=0),
            'sum':dict(profiles=4418,source_valuations=28752,target_valuations=295488,
                source_inverses=21522,target_inverses=21522,native_models=21522,
                constant_profiles=3224,zero_source_profiles=32,cases=2209,
                positive_strict_pairs=1120,zero_strict_pairs=1089),
            'slice':dict(profiles=1620,target_valuations=7122,restriction_profiles=3942,
                restriction_worlds=7122,boundary_fibers=3980,fiber_source_inverses=905,
                fiber_target_inverses=905,positive_fibers=567,zero_fibers=3413,
                source_inverses=905,target_inverses=905,zero_boundary_profiles=536,
                zero_helper_profiles=536)})
        self.assertEqual(report['parity_slices_rejected_corruptions'],165)
        self.assertTrue({'NPFormal.ParityBounds.decision_pareto','NPFormal.ParityBounds.exact_pareto',
            'NPFormal.ParityBounds.strict_pareto','NPFormal.ParityBounds.multiplier_capacity',
            'NPFormal.ParityBounds.minimum_decision_counted','NPFormal.FiniteCNFSlices.fiberWitnesses',
            'NPFormal.IsolatedModels.clause_lower','NPFormal.ParityNative.rows_equal'}<=set(expected))
        self.assertEqual(report['seeded_rows_cross_language'],dict(profiles=3454,source_valuations=8094,
            target_valuations=498286,source_inverses=9858,target_inverses=9858,native_models=9858,
            zero_width_profiles=428,empty_term_profiles=142,overflowing_source_worlds=1414,
            complete_target_profiles=2476,model_set_profiles=978,cases=1727,
            positive_strict_pairs=1529,zero_strict_pairs=198))
        self.assertEqual(report['seeded_rows_rejected_corruptions'],58)
        self.assertTrue({'NPFormal.SeededWords.reference_savings','NPFormal.SeededRows.ordinaryWitnesses',
            'NPFormal.SeededRows.strict_count_eq','NPFormal.SeededRows.integer_count_eq',
            'NPFormal.WeightedRows.compareWord_valid'}<=set(expected))
        self.assertEqual(report['arithmetic_circuits_cross_language'],{'profiles': 7312, 'complete_profiles': 7020, 'sampled_profiles': 280, 'cost_profiles': 12, 'source_worlds': 22600, 'source_models': 13347, 'target_valuations': 1387140, 'source_inverses': 13347, 'target_inverses': 13347, 'complete_target_models': 13167, 'sampled_target_models': 180, 'zero_width_profiles': 90, 'overflow_worlds': 2990, 'overflow_distinguishing_worlds': 254, 'unused_source_worlds': 13944, 'cases': 3656, 'positive_strict_pairs': 1517, 'zero_strict_pairs': 2133})
        self.assertEqual(len(report['arithmetic_circuits_rejected_corruptions']),24)
        self.assertEqual(report['ilp_frontend_cross_language'],{'profiles': 4520, 'source_valuations': 41728, 'target_valuations': 516869, 'source_models': 35316, 'source_inverses': 35316, 'target_inverses': 35316, 'native_target_models': 35316, 'complete_profiles': 2916, 'model_set_profiles': 1580, 'cost_profiles': 24, 'impossible_profiles': 736, 'arithmetic_profiles': 1756, 'mixed_profiles': 172, 'prefix_profiles': 54, 'empty_matrix_profiles': 80, 'zero_source_profiles': 32, 'unused_source_worlds': 13120, 'cases': 565, 'positive_strict_pairs': 1856, 'zero_strict_pairs': 392})
        self.assertEqual(len(report['ilp_frontend_rejected_corruptions']),30)
        self.assertEqual(report['cell_width_cross_language'],{'obstruction': {'counterexamples': 5, 'boundary_worlds': 72, 'relation_profiles': 278, 'relation_triples': 132130, 'raw_rows': 72, 'row_triples': 23417, 'closed_relation_counts': {'0': 2, '1': 4, '2': 16, '3': 166}}, 'cells': {'profiles': 14, 'source_valuations': 240, 'target_valuations': 552, 'source_inverses': 108, 'target_inverses': 108, 'native_models': 108, 'invalid_fibers': 168, 'positive_strict_pairs': 7}, 'transport': {'profiles': 6200, 'source_valuations': 24680, 'target_valuations': 37020, 'boundary_fibers': 18552, 'source_inverses': 2346, 'target_inverses': 2346, 'native_models': 2346, 'zero_dimension_profiles': 8, 'aliased_port_profiles': 2064, 'positive_strict_pairs': 581, 'zero_strict_pairs': 2519, 'normalized_formulas': 522}, 'codecs': {'profiles': 3985, 'complete_prefix_profiles': 1905, 'sampled_wide_profiles': 80, 'adder_codec_profiles': 2000, 'zero_boundary_profiles': 23}})
        self.assertEqual(len(report['cell_width_rejected_corruptions']),45)
        self.assertTrue({'NPFormal.MajorityClosure.coded_width_lower',
            'NPFormal.CountedFibers.padded_count','NPFormal.CountedFibers.reindexed_count',
            'NPFormal.CellWidths.counted_minimum_width','NPFormal.CellWidths.rawWitnesses',
            'NPFormal.CellWidthCodecs.full_minimum','NPFormal.CellWidthCodecs.half_minimum',
            'NPFormal.CellWidthCodecs.full_exact','NPFormal.CellWidthCodecs.full_strict'}<=set(expected))
        self.assertTrue({'NPFormal.ILPFrontend.reduction','NPFormal.ILPFrontend.count_eq',
            'NPFormal.ILPFrontend.strict_count_eq','NPFormal.ILPFrontend.width_eq',
            'NPFormal.HybridCompiler.grouped_parameters','NPFormal.ILPSizeBounds.output_dominance',
            'NPFormal.ILPSizeBounds.id_width_dominance'}<=set(expected))
        self.assertTrue({'NPFormal.WordCircuits.arithmetic','NPFormal.WordCircuits.withFalse_parameters',
            'NPFormal.ConstantComparison.compileLSB_valid','NPFormal.ArithmeticCircuits.integer_valid',
            'NPFormal.MemoizedPrograms.strict_encode_correct'} <= set(expected))
        self.assertEqual(report['functional_blocks_cross_language'],dict(catalogues=2,catalogue_entries=196,
            catalogue_valuations=5232,raw_codes=1696,raw_clause_valuations=44912,programs=65,profiles=2424,
            source_valuations=15136,source_tag_valuations=22704,target_valuations=122904,
            source_inverses=10737,target_inverses=10737,exact_models=3579,division_models=7158,
            positive_profiles=1910,negative_profiles=514,positive_strict_pairs=955,zero_dimension_profiles=16,
            zero_block_profiles=76,constrained_profiles=1164,asserted_profiles=1260))
        self.assertEqual(len(report['functional_blocks_rejected_corruptions']),23)
        self.assertEqual(report['half_adder_certificates']['replayed'],4)
        self.assertTrue(report['half_adder_certificates']['strict_division_reference_dominated'])
        self.assertTrue({'NPFormal.FunctionalBlocks.Program.concat_eval',
            'NPFormal.FunctionalBlocks.Program.source_preserved',
            'NPFormal.FunctionalBlocks.Program.ordinaryAssertedWitnesses',
            'NPFormal.HalfAdderBounds.decision_pareto','NPFormal.HalfAdderBounds.strict_pareto'}<=set(expected))
        self.assertEqual(report['full_adder_cross_language'],dict(catalogues=3,catalogue_entries=743,
            catalogue_valuations=67616,raw_codes=5951,raw_clause_valuations=534432,
            profiles=576,source_tag_valuations=6000,target_valuations=48000,source_inverses=6000,
            target_inverses=6000,exact_target_models=2000,division_target_models=4000))
        self.assertEqual(len(report['full_adder_rejected_corruptions']),21)
        self.assertEqual(report['full_adder_certificates']['replayed'],4)
        self.assertTrue(report['full_adder_certificates']['strict_division_reference_dominated'])
        self.assertTrue({'NPFormal.WitnessCover.check_sound','NPFormal.BoundedCatalogue.size_lower',
            'NPFormal.FullAdderCell.ordinaryWitnesses','NPFormal.FullAdderCell.strict_count_eq',
            'NPFormal.FullAdderBounds.decision_pareto','NPFormal.FullAdderBounds.strict_pareto'}<=set(expected))
        self.assertEqual(report['weighted_rows_cross_language'],dict(row_profiles=26811,row_valuations=402345,
            normalization_values=804690,row_cost_profiles=11168,cost_coordinate_checks=67008,
            profiles=822,supported_profiles=802,unsupported_profiles=20,source_valuations=3556,
            raw_target_valuations=2543,bounded_target_valuations=12959,source_models=1201,
            raw_target_inverses=1201,bounded_target_inverses=1201,positive_profiles=283,negative_profiles=519))
        self.assertEqual(set(report['weighted_rows_rejected_corruptions']),{
            'wrong-degree','wrong-normalized_bound','wrong-total_weight','wrong-light_weight',
            'wrong-clause-sign','wrong-row-classification','wrong-normalized-LE-value','wrong-normalized-GE-value',
            'wrong-direct-row-cost','wrong-arithmetic-row-cost','omitted-zero-variable-row','omitted-row-world',
            'omitted-conjunction-profile','forged-arithmetic-branch-admission','false-row-not-compacted',
            'omitted-free-coordinate','wrong-prefix-helper-count','wrong-fresh-prefix-literal','omitted-source-world',
            'omitted-raw-target-world','omitted-bounded-target-world','wrong-raw-source-image',
            'wrong-bounded-source-inverse','wrong-raw-target-inverse','wrong-bounded-target-decoder','forged-bounded-target-truth'})
        self.assertTrue({'NPFormal.RowNormalization.normalized_bound_switch',
            'NPFormal.WeightedClause.complete_criterion','NPFormal.RowClauseBridge.arbitrary_clause_occurrence_minimum',
            'NPFormal.ClausalFrontend.support_check_iff','NPFormal.ClausalFrontend.witnesses',
            'NPFormal.ClausalFrontend.count_eq','NPFormal.ClausalFrontend.bounded_count',
            'NPFormal.ClausalFrontend.bounded_parameters','NPFormal.WeightedRowCosts.direct_dominance'}<=set(expected))
        self.assertEqual(report['polarity_cross_language'],dict(construction_profiles=6822,
            source_valuations=115584,target_valuations=72302,source_models=28496,target_models=28496,
            source_images=28496,target_inverses=28496,positive_profiles=3752,negative_profiles=3070,
            strict_payload_savings=1345,positive_payload_savings=1190,incomparable_style_profiles=18,
            generic_profiles=1043,generic_source_valuations=4051,generic_target_valuations=4051,
            generic_models=2270,generic_target_inverses=2270,frontier_profiles=1539,frontier_masks=22809,
            frontier_source_valuations=22809,frontier_target_valuations=353817,frontier_models=91500,
            nonempty_internal_profiles=612,conflict_free_internal_profiles=18,
            prefix_suboptimal_profiles=147,positive_prefix_suboptimal_profiles=147,
            checked_improvement_profiles=147,checked_suboptimal_profiles=0,arbitrary_proposals_checked=22809))
        self.assertEqual(set(report['polarity_rejected_corruptions']),{
            'wrong-flipped-prefix','wrong-complemented-coefficient','wrong-affine-RHS-shift',
            'wrong-prefix-source-encoder','wrong-prefix-target-decoder','wrong-prefix-conflict-statistic',
            'nonminimal-polarity-coefficient-width','omitted-polarity-source-world','omitted-polarity-target-world',
            'omitted-zero-variable-polarity-profile','constant-false-polarity-made-true','nonminimal-unit-RHS-field',
            'wide-complement-sign-flipped','omitted-generic-switch-mask','generic-typed-target-inverse',
            'omitted-generic-target-inverse','generic-free-world-deleted','omitted-frontier-mask',
            'omitted-frontier-target-world','wrong-frontier-target-truth','forged-one-bit-minimum',
            'forged-complete-field-frontier','prefix-falsely-claimed-optimal',
            'wrong-greedy-tie-order','wrong-greedy-proposal','wrong-selected-mask','wrong-selector-eligibility',
            'wrong-proposal-acceptance','forged-arbitrary-mask-acceptance','wrong-arbitrary-mask-fallback'})
        self.assertEqual(report['checked_masks_cross_language'],dict(certificate_profiles=2347,
            accepted_certificates=39,rejected_certificates=2308,certified_masks=294,certified_target_valuations=2218,
            or_profiles=10,or_source_valuations=1023,or_exact_valuations=1023,or_strict_valuations=2046,
            or_source_models=1013,or_strict_models=2026))
        self.assertEqual(set(report['checked_masks_rejected_corruptions']),{
            'forged-clique-classes','forged-independent-witness','wrong-certificate-size','invalid-certificate-accepted',
            'missing-empty-certificate','missing-certified-threshold','wrong-certified-mask','wrong-certified-world',
            'missing-OR-arity','wrong-OR-coefficient','wrong-OR-field-width','wrong-strict-free-column',
            'wrong-OR-source-image','wrong-strict-target-tag','missing-strict-target-world','forged-strict-payload'})
        self.assertTrue({'NPFormal.SubsetChecked.reduction','NPFormal.SubsetChecked.count_eq',
            'NPFormal.SubsetChecked.dominance','NPFormal.SubsetChecked.output_parameters',
            'NPFormal.CliquePartitionCertificate.check_iff','NPFormal.CliquePartitionCertificate.certified_optimal',
            'NPFormal.ILPCountBounds.dense_optimal','NPFormal.ILPCountBounds.strict_dense_optimal',
            'NPFormal.SubsetOR.production_count','NPFormal.SubsetOR.production_dense_optimal',
            'NPFormal.Testing.SubsetCases.cached_adjacent'}<=set(expected))
        self.assertTrue({'NPFormal.BooleanSwitch.witnesses','NPFormal.BooleanSwitch.dimensions',
            'NPFormal.SubsetFieldWidths.closed_coefficient','NPFormal.SubsetFieldWidths.closed_rhs',
            'NPFormal.SubsetSwitch.exists_one','NPFormal.SubsetSwitch.one_optimal','NPFormal.SubsetSwitch.no_one_optimal',
            'NPFormal.CardinalityPolarity.negative_minimal','NPFormal.CardinalityPolarity.balanced_minimal',
            'NPFormal.CardinalityPolarity.payload_minimum','NPFormal.SubsetPolarity.reduction',
            'NPFormal.SubsetPolarity.count_eq','NPFormal.SubsetPolarityBounds.output_parameters',
            'NPFormal.SubsetPolaritySelection.payload_below_raw','NPFormal.SubsetPolaritySelection.unit_capacity'} <= set(expected))
        self.assertEqual(report['subset_ilp_cross_language'],dict(profiles=6822,
            source_valuations=115584,target_valuations=93943,source_models=28496,target_models=28496,
            source_images=28496,target_inverses=28496,positive_profiles=3752,negative_profiles=3070,
            modes=dict(reference=3411,rows=2017,false=1376,unique=18),strictly_smaller_profiles=2700,
            positive_size_savings=1327,linear_profiles=289,linear_valuations=1043,linear_models=582,
            sparse_guard_profiles=3,nonvacuous_deletion_counterexample=True))
        self.assertEqual(set(report['subset_ilp_rejected_corruptions']),{
            'wrong-pair-row-coefficient','wrong-integer-nonzero-count','wrong-ILP-source-encoder',
            'wrong-canonical-source-reconstruction','false-empty-row-made-true','vacuous-row-retention-flag',
            'nonminimal-negative-coefficient-width','omitted-ILP-target-world','omitted-zero-variable-profile',
            'wide-coefficient-signed-width-off-by-one','wide-coefficient-sign-flipped','free-Boolean-model-deleted',
            'duplicate-index-singleton-sum','aliased-pair-support-two','zero-coefficient-support-two'})
        self.assertTrue({'NPFormal.BinaryILP.false_format_minimum','NPFormal.SubsetILP.reduction',
            'NPFormal.SubsetILP.count_eq','NPFormal.SubsetILPBounds.output_parameters',
            'NPFormal.SubsetILPBounds.compact_dominance','NPFormal.ILPCosts.pack_sublist',
            'NPFormal.SubsetRowBounds.coefficient_bits','NPFormal.SubsetRowBounds.rhs_bits'} <= set(expected))
        self.assertEqual(report['subset_cross_language'],dict(graph_profiles=82,profiles=6822,
            source_valuations=115584,target_valuations=115584,source_models=28496,target_models=28496,
            source_images=28496,target_inverses=28496,positive_profiles=3752,negative_profiles=3070,
            below_zero_profiles=1968,above_order_profiles=2460,signed_profiles=1235,signed_range_checks=15789,
            field_profiles=159,field_range_checks=1273,subtraction_profiles=305,signature_profiles=210,
            signature_valuations=3202,count_only_counterexamples=36,restrictive_threshold_counterexample=True))
        self.assertEqual(set(report['subset_rejected_corruptions']),{
            'uncomplemented-target-edge','clipped-negative-threshold','wrong-subset-encoder',
            'wrong-subset-decoder','omitted-subset-valuation','omitted-empty-subset-profile',
            'wrong-signed-boundary-width','absolute-negative-magnitude','zero-bit-field-admitted',
            'zero-bit-empty-list','subtraction-one-bit-short','aggregate-count-as-labelled-signature',
            'omitted-empty-graph-signature','restrictive-threshold-relabeled-loose'})
        self.assertTrue({'NPFormal.SignedWidths.field_minimum','NPFormal.SignedWidths.subtract_width',
            'NPFormal.GraphComplements.edge_count','NPFormal.SubsetDuality.reduction','NPFormal.SubsetDuality.count_eq',
            'NPFormal.SubsetBounds.output_parameters','NPFormal.SubsetBounds.format_optimum',
            'NPFormal.SubsetSignatures.fixed_codec_optimum','NPFormal.SubsetSignatures.candidate_factor_one',
            'NPFormal.witness_factor_one'} <= set(expected))
        self.assertEqual(report['tsp_cost_cross_language'],dict(graph_profiles=79,
            source_valuations=25985,target_valuations=51970,source_models=26,target_models=52,
            source_products=52,target_reconstructions=52,weight_entries=2360,width_profiles=618,
            cost_profiles=4686,cost_budget_valuations=234300,minimum_profiles=1280,
            normalization_cases=29562,below_minimum_cases=2438,tight_profiles=1024,
            tight_source_valuations=27648,tight_support_profiles=64,tight_support_valuations=1728,
            tight_source_models=736,tight_support_models=4,tight_products=4,
            underflow_counterexample=True,missing_minimum_counterexample=True,
            slack_support_counterexample=True,nonmetric_positive_counterexample=True))
        self.assertEqual(set(report['tsp_cost_rejected_corruptions']),{
            'wrong-large-unsigned-width','wrong-metric-budget-width','wrong-zero-cost-budget',
            'wrong-graph-tour-encoder','wrong-support-decoder','non-tight-support-admission',
            'saturating-budget-counterexample-erased','missing-lower-bound-admission',
            'omitted-empty-cost-profile'})
        self.assertTrue({'NPFormal.BinaryWidths.minimum','NPFormal.WeightedCosts.normalize',
            'NPFormal.WeightedTours.tightReduction','NPFormal.HamiltonianCosts.reduction',
            'NPFormal.HamiltonianCosts.count_eq','NPFormal.HamiltonianCosts.metric_triangle',
            'NPFormal.HamiltonianCosts.unsigned_format_optimum',
            'NPFormal.HamiltonianCosts.positive_format_optimum'} <= set(expected))
        self.assertEqual(report['template_edge_cross_language'],dict(profiles=5180,template_tables=74,
            pair_valuations=298794,diagonal_valuations=57084,code_products=55709,
            edge_reconstructions=55709,empty_edge_profiles=83))
        self.assertEqual(set(report['template_edge_rejected_corruptions']),{'wrong-template-edge-count',
            'wrong-internal-external-tag','reversed-source-arc-code','missing-edge-code',
            'missing-target-pair','target-self-loop','omitted-empty-template-profile'})
        self.assertTrue({'NPFormal.FiniteEdgeCodes.two_edges','NPFormal.TemplateEdgeCounts.witnesses',
            'NPFormal.TemplateEdgeCounts.edge_count','NPFormal.TemplateCostBounds.split_parameters',
            'NPFormal.TemplateCostBounds.small_parameters','NPFormal.TemplateCostBounds.internal_edge_minimum',
            'NPFormal.TemplateCostBounds.simultaneous_optimum'} <= set(expected))
        self.assertEqual(report['hamiltonian_split_cross_language'],dict(profiles=73,source_valuations=2514,
            target_valuations=211005,source_models=24,target_models=24,codec_products=24,
            full_target_profiles=6,sampled_target_profiles=67,positive_profiles=18,negative_profiles=55,
            target_edges_checked=636,obstruction_profiles=2,obstruction_counted_functions=46943))
        self.assertEqual(set(report['hamiltonian_split_rejected_corruptions']),{'wrong-split-order',
            'missing-forced-edge','wrong-expansion-map','wrong-contraction-map','missing-source-order',
            'missing-target-order','two-port-false-positive-erased'})
        self.assertTrue({'NPFormal.TraversalNeighbors.degree_two','NPFormal.SplitPathContraction.root_block',
            'NPFormal.SplitPathContraction.all_blocks','NPFormal.SplitPathContraction.reconstructed',
            'NPFormal.DirectedSplit.reduction','NPFormal.DirectedSplit.count_eq',
            'NPFormal.TwoPortObstruction.no_decision','NPFormal.TwoPortObstruction.no_uniform',
            'NPFormal.UniformCycleTemplate.vertex_optimum'} <= set(expected))
        self.assertEqual(report['symmetry_cross_language'],dict(involution_profiles=4331,involution_worlds=17066,
            valid_involution_profiles=15,generic_products=52,rotation_valuations=872,reversal_valuations=152,
            dihedral_valuations=870,bidirected_profiles=76,bidirected_source_valuations=16610,
            bidirected_target_valuations=16604,bidirected_source_models=13,bidirected_target_models=26,
            bidirected_products=26,bidirected_positive_profiles=11,guard_valuations=2,aggregate_count_counterexample=True))
        self.assertEqual(report['hamiltonian_variants_cross_language'],dict(profiles=176,source_valuations=7016,
            target_valuations=243496,product_witnesses=300,reconstructed_models=300,
            strict_positive_profiles=24,exact_positive_profiles=18,full_target_profiles=328,sampled_target_profiles=24))
        self.assertEqual(set(report['symmetry_rejected_corruptions']),{'fixed-point-count-ratio','wrong-rotation-tag',
            'wrong-dihedral-phase','undirected-two-cycle-leak','wrong-bidirected-tag','omitted-empty-involution'})
        self.assertEqual(set(report['hamiltonian_variants_rejected_corruptions']),{'wrong-unrooted-factor',
            'wrong-target-orbit-tag','wrong-compiled-source-tag-image','missing-source-tag',
            'missing-target-valuation','zero-small-graph-factor'})
        self.assertTrue({'NPFormal.InvolutionNormalization.witnesses','NPFormal.TraversalSymmetry.reversal',
            'NPFormal.TraversalSymmetry.rotation','NPFormal.TraversalSymmetry.dihedral',
            'NPFormal.FiniteGraphCounts.doubled','NPFormal.BidirectedHamiltonian.reduction',
            'NPFormal.BidirectedHamiltonian.vertex_optimum','NPFormal.BidirectedHamiltonian.recover_count',
            'NPFormal.HamiltonianVariants.reduction','NPFormal.HamiltonianVariants.threeReduction',
            'NPFormal.HamiltonianVariants.recover_count'} <= set(expected))
        self.assertEqual(report['hamiltonian_cross_language'],dict(matrix_profiles=531,matrix_valuations=531,
            matrix_models=10,graph_profiles=88,source_valuations=3508,target_valuations=121748,
            codec_witnesses=116,graph_target_models=58,full_target_profiles=164,sampled_target_profiles=12,
            positive_graph_profiles=21,negative_graph_profiles=67,small_graph_shortcuts=6,
            directed_two_cycle=True,undirected_two_cycle_rejected=True,triangle_orientation=True))
        self.assertEqual(set(report['hamiltonian_rejected_corruptions']),{'accepted-zero-matrix',
            'wrong-nonarc-count','omitted-orientation-clause','wrong-cycle-encoder',
            'wrong-rooted-cycle-decoder','omitted-empty-graph'})
        self.assertTrue({'NPFormal.PermutationMatrix.witnesses','NPFormal.HamiltonianMatrix.matrixWitnesses',
            'NPFormal.FiniteCNF.reindexWitnesses','NPFormal.HamiltonianEncoding.reduction',
            'NPFormal.HamiltonianEncoding.threeReduction','NPFormal.HamiltonianEncoding.count_eq',
            'NPFormal.HamiltonianBounds.large_parameters','NPFormal.HamiltonianBounds.prefix_helpers',
            'NPFormal.HamiltonianBounds.three_parameters'} <= set(expected))
        self.assertEqual(report['layout_cross_language'],dict(layout_profiles=441,layout_valuations=8512,
            model_witnesses=3750,compiler_profiles=8,compiler_valuations=606,compiler_witnesses=164,
            nonuniform_profiles=3,shared_division_saving_profiles=2))
        self.assertEqual(set(report['layout_rejected_corruptions']),{'overlapping-private-coordinates',
            'changed-emitted-sign','wrong-assignment-inverse','missing-target-assignment',
            'incorrect-additive-cost','wrong-global-division-tag','duplicated-source-tag-image','omitted-empty-layout'})
        self.assertTrue({'NPFormal.PrivateLayout.private_index_injective','NPFormal.PrivateLayout.emit_semantics',
            'NPFormal.PrivateLayout.modelsEquiv','NPFormal.PrivateLayout.uniform','NPFormal.PrivateLayout.decision',
            'NPFormal.FlatPadding.witnesses','NPFormal.FlatPadding.count_factor',
            'NPFormal.OR4Compiler.exact_optimal_in_class','NPFormal.OR4Compiler.strict_optimal_in_class',
            'NPFormal.OR4Compiler.decision_semantics','NPFormal.OR4Compiler.strict_helper_lower'} <= set(expected))
        self.assertEqual(report['core_cross_language'],dict(generic_profiles=1380,generic_valuations=7776,
            generic_unsat_profiles=892,generic_sat_profiles=488,cnf_profiles=6114,cnf_valuations=690500,
            minimal_zero_core_profiles=2599,zero_hot_profiles=1364,two_core_profiles=12,three_core_profiles=360,four_core_profiles=24,
            nested_profiles=1365,nested_valuations=12744,reflected_profiles=63,equal_count_without_inclusion_profiles=288,
            negative_port_required_profiles=54,full_capacity_extra_profiles=322,
            joint_capacity_profiles=622,rowwise_counterexample_profiles=2,simultaneous_uniform_minimum_profiles=2,
            incomplete_worlds_counterexample=True,pure_count_counterexample=True))
        self.assertEqual(report['occurrence_cross_language'],dict(unit_profiles=3095,parameter_profiles=3095,unit_valuations=26048,
            boundary_fibers=4200,positive_fibers=418,zero_fibers=3782,product_witnesses=1082,witness_valuations=112,
            guard_valuations=10,single_port_counterexample=True,missing_unit_counterexample=True,zero_factor_counterexample=True))
        self.assertTrue({'NPFormal.UnitElimination.forcedEquiv','NPFormal.PrivateUnit.fiberEquiv',
            'NPFormal.PrivateUnit.count_factor','NPFormal.UnitElimination.clause_partition',
            'NPFormal.UnitElimination.occurrence_partition','NPFormal.UnitElimination.exact_width',
            'NPFormal.CoreCapacity.retained_helpers_two',
            'NPFormal.LayoutCosts.sublist_slack','NPFormal.OR4Occurrence.uniform_occurrence_minimum',
            'NPFormal.OR4Occurrence.exact_size_optimum','NPFormal.OR4Occurrence.strict_size_optimum',
            'NPFormal.OR4Witnesses.exactWitnesses','NPFormal.OR4Witnesses.strictWitnesses'} <= set(expected))
        self.assertTrue({'NPFormal.MonotoneFibers.filter_reflect','NPFormal.UniformPorts.no_uniform',
            'NPFormal.OR4CoreGeometry.almost_full','NPFormal.OR4CoreBounds.uniform_clause_minimum'} <= set(expected))
        self.assertTrue({'NPFormal.MinimalCores.extract','NPFormal.MinimalCores.no_autarky',
            'NPFormal.FiniteCores.check_correct','NPFormal.FiniteCores.minimize_correct',
            'NPFormal.RetainedCores.literal_budget','NPFormal.RetainedCores.finite_core_correct',
            'NPFormal.OR4CoreBounds.decision_size_optimum','NPFormal.OR4CoreBounds.uniform_small_core'} <= set(expected))
        comp=report['component_cross_language']
        self.assertEqual({key:comp[key] for key in ('split_profiles','split_valuations','guard_profiles','support_cut_profiles','residue_profiles')},
            dict(split_profiles=24710,split_valuations=197232,guard_profiles=1863,support_cut_profiles=48683,residue_profiles=96))
        self.assertTrue(comp['composite_modulus_counterexample'] and comp['tight_support_counterexample'])
        self.assertGreater(comp['positive_split_profiles'],0);self.assertGreater(comp['zero_split_profiles'],0)
        self.assertGreater(comp['rejected_guard_profiles'],0);self.assertGreater(comp['applicable_cut_profiles'],0)
        self.assertTrue({'NPFormal.OR5Optimality.size_optimum','NPFormal.OR5Optimality.strict_size_optimum',
            'NPFormal.OR5Optimality.occurrence_minimum','NPFormal.FourSetCuts.disconnected',
            'NPFormal.CNFComponentBounds.split_impossible','NPFormal.CNFDisjoint.modelEquiv'} <= set(expected))
        self.assertEqual(report['signature_cross_language'],dict(signature_profiles=61613,unique_signature_profiles=61429,
            normalized_triples=51735,raw_triples=9261,coherence_profiles=360,free_bit_profiles=522,
            free_bit_valuations=4132,actual_or5_valuations=160))
        self.assertTrue({'NPFormal.OR5Optimality.clause_minimum','NPFormal.OR5Optimality.clause_optimum',
            'NPFormal.ClauseSignatures.count_signature','NPFormal.ClauseCompatibility.triple_flag',
            'NPFormal.CNFFreeBit.modelEquiv','NPFormal.SupportCompression.compressed_covers',
            'NPFormal.UnitElimination.occurrences_from_clauses'} <= set(expected))
        self.assertEqual(report['cnf_cube_cross_language'],dict(clause_profiles=360,clause_valuations=2443,
            pair_profiles=820,unit_profiles=2088,unit_valuations=8416,positive_unit_profiles=239,
            zero_unit_profiles=1849,optimum_valuations=96))
        self.assertTrue({'NPFormal.OR4Optimality.size_optimum','NPFormal.OR4Optimality.strict_size_optimum',
            'NPFormal.OR4Optimality.decision_correct','NPFormal.UnitElimination.count_factor',
            'NPFormal.UnitElimination.mersenne_unit_literals','NPFormal.CNFCubes.falsifier_cube'} <= set(expected))
        self.assertEqual(report['recurrence_cross_language'],dict(cost_cases=511,successor_profiles=142,successor_valuations=2104,emitted_cnf_valuations=60))
        self.assertTrue({'NPFormal.ORRecurrence.all_arity_sizes','NPFormal.ModelSuccessor.count','NPFormal.ModelSuccessor.rows_semantics'} <= set(expected))
        self.assertEqual(report['recoding_cross_language'],dict(valuations=112,pair_signatures=44))
        self.assertEqual(report['optimality_cross_language'],dict(cube_profiles=121,cube_valuations=1555,or5_valuations=224,density_formulas=474,three_clause_signatures=1672))
        self.assertEqual(report['or_family_cross_language'],dict(source_valuations=523,even_valuations=341,cost_cases=11,or6_valuations=448,projection_profiles=1023,projection_valuations=7512,support_valuations=1365))
        self.assertTrue({'NPFormal.CNFDensity.mersenne_variables','NPFormal.ORFamily.evenIndex',
                         'NPFormal.CountedProjection.weighted_count','NPFormal.CountedProjection.table',
                         'NPFormal.SupportCompression.mersenne_sizes','NPFormal.IsolatedOR6.size_optimum'} <= set(expected))
        self.assertTrue({'NPFormal.IsolatedOR4.vectorEquivalence','NPFormal.IsolatedOR4.strictCodeEquivalence',
                         'NPFormal.IsolatedOR4.pair_no_multiple_fifteen','NPFormal.IsolatedOR4.source_vector_semantics',
                         'NPFormal.IsolatedOR4.target_vector_semantics','NPFormal.WitnessEquiv.restrict'} <= set(expected))
        self.assertEqual(report['flat_cross_language'],dict(formulas=1373,source_assignments=5518,target_assignments=19438))
        self.assertEqual(report['cover_certificates']['global_helper_bounds'],4)
        self.assertEqual(report['contract_cross_language']['bridge_formulas'],522)
        self.assertEqual(report['contract_cross_language']['bridge_assignments'],2066)
        self.assertEqual(report['contract_cross_language']['gate_assignments'],272)
        self.assertGreater(report['memory']['hard_bytes'],0)
        self.assertLessEqual(report['memory']['hard_bytes'],2000000000)
        self.assertLessEqual(report['peak_job_commit_bytes'],report['memory']['hard_bytes'])
        self.assertTrue(all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in report['audited_declarations'].values()))
        for path,digest in report['sha256'].items():self.assertEqual(hashlib.sha256((ROOT/path).read_bytes()).hexdigest(),digest,path)
        self.assertIn('not formally verified',report['limitation'])

    def test_partition_tag_research_is_checked_but_not_a_full_constructor_proof(self):
        folder=ROOT/'research/partition_tags'
        proof=json.loads((folder/'Superincreasing.json').read_text(encoding='utf-8'))
        self.assertTrue(proof['successful'])
        self.assertFalse(proof['canonical_admission'] or proof['full_partition_constructor_proved'])
        declarations=re.findall(r'^(?:def|theorem) (\w+)',(folder/'Superincreasing.lean').read_text(encoding='utf-8'),re.M)
        self.assertEqual(set(proof['audited_declarations']),{'NPFormal.PartitionTags.'+name for name in declarations})
        self.assertEqual(len(declarations),13)
        self.assertEqual(len(proof['fixtures']),45)
        for axioms in proof['audited_declarations'].values():
            self.assertTrue(set(axioms)<={'propext','Classical.choice','Quot.sound'})
        for path,digest in proof['sha256'].items():
            self.assertEqual(hashlib.sha256((ROOT.parent/path).read_bytes()).hexdigest(),digest,path)
        native=json.loads((folder/'experiment.json').read_text(encoding='utf-8'))
        self.assertTrue(native['successful'])
        self.assertFalse(native['production_admission'])
        self.assertEqual(native['stats'],dict(cases=2401,source_worlds=72380,target_worlds=716702,
            source_inverses=17619,target_inverses=17619,complete_profiles=2394,model_set_profiles=7,
            strict_bit_improvements=290,raw_control_profiles=2394,strict_positive_controls=1896,zero_controls=498))
        for path,digest in native['sha256'].items():
            self.assertEqual(hashlib.sha256((ROOT.parent/path).read_bytes()).hexdigest(),digest,path)
        from np.research.partition_tags import payload_certificate as payload
        finite=json.loads((folder/'payload_certificate.json').read_text(encoding='utf-8'))
        self.assertTrue(finite['successful'])
        self.assertFalse(finite['canonical_admission'] or finite['lean_admission'] or finite['whole_reduction_optimality'])
        self.assertEqual(payload.check(finite['certificate']),finite['stats'])
        self.assertEqual(payload.corruptions(finite['certificate']),finite['rejected_corruptions'])
        self.assertEqual(json.loads(json.dumps(payload.attaining_codecs())),finite['attainment'])
        self.assertEqual(finite['minima'],dict(normalized_exact=14,
            normalized_uniform_with_factor_one_allowed=14,raw_exact=10,
            raw_uniform_with_factor_one_allowed=10,raw_strict_uniform=14,
            normalized_strict_uniform=16,decision=0))
        self.assertEqual(finite['lower_bounds_only'],{})
        for path,digest in finite['sha256'].items():
            self.assertEqual(hashlib.sha256((ROOT.parent/path).read_bytes()).hexdigest(),digest,path)
        for report in (proof,native,finite):
            self.assertLessEqual(report['peak_job_commit_bytes'],report['memory']['hard_bytes'])
            self.assertLessEqual(report['memory']['hard_bytes'],2_000_000_000)

    def test_helper_exclusions_reuse_current_complete_catalogues_without_global_upgrade(self):
        report=json.loads((ROOT/'formal/verification.json').read_text(encoding='utf-8'))
        self.assertEqual(report['representation_cross_language'],dict(scenarios=2048,code_valuations=526,catalogue_valuations=6656,exclusions=8,shared_catalogues=5))
        records=json.loads((ROOT/'formal/representation_examples.json').read_text(encoding='utf-8'))
        self.assertEqual(len(records['examples']),8)
        self.assertEqual(len(records['catalogues']),5)
        for record in records['examples']:self.assertIn(record['theorem'],report['audited_declarations'])
        for path,digest in records['generated_modules'].items():
            self.assertEqual(hashlib.sha256((ROOT/'formal'/path).read_bytes()).hexdigest(),digest,path)
        from np.registry import registry
        from np.optimality.proof_reuse import formal_components
        evidence=formal_components(registry())
        self.assertTrue(evidence['current'])
        atlas=json.loads((ROOT/'optimality_atlas.json').read_text(encoding='utf-8'))
        self.assertEqual(atlas['shared_formal_components'],evidence)
        component_ids={component['id'] for component in evidence['components']}
        self.assertEqual(len(component_ids),len(evidence['components']))
        self.assertTrue(all(entry['lean_scoped_components'] for entry in atlas['primitives']))
        route_semantics=evidence['numeric_route_semantics']
        self.assertTrue(route_semantics['current'])
        self.assertEqual(route_semantics['exact_routes'],report['numeric_routes_proved'])
        self.assertFalse(route_semantics['full_route_optimality'])
        graph_semantics=evidence['graph_route_semantics']
        self.assertTrue(graph_semantics['current'])
        self.assertEqual(graph_semantics['exact_routes'],report['graph_routes_proved'])
        self.assertFalse(graph_semantics['full_route_optimality'])
        csp_semantics=evidence['csp_route_semantics']
        self.assertTrue(csp_semantics['current'])
        self.assertEqual(csp_semantics['exact_routes'],report['csp_routes_proved'])
        self.assertEqual(csp_semantics['exact_primitives'],report['csp_typed_primitives'])
        self.assertFalse(csp_semantics['full_route_optimality'])
        subset_semantics=evidence['subset_route_semantics']
        self.assertTrue(subset_semantics['current'])
        self.assertEqual(subset_semantics['exact_routes'],report['subset_routes_proved'])
        self.assertEqual(subset_semantics['exact_primitives'],report['subset_cnf_typed_primitives'])
        self.assertFalse(subset_semantics['full_route_optimality'])
        destination_semantics=evidence['subset_destination_route_semantics']
        self.assertTrue(destination_semantics['current'])
        self.assertEqual(destination_semantics['exact_routes'],report['subset_destination_routes_proved'])
        self.assertEqual(destination_semantics['exact_primitives'],report['subset_destination_typed_primitives'])
        self.assertFalse(destination_semantics['full_route_optimality'])
        cover_semantics=evidence['exact_cover_route_semantics']
        self.assertTrue(cover_semantics['current'])
        self.assertEqual(cover_semantics['exact_routes'],report['exact_cover_routes_proved'])
        self.assertEqual(len(cover_semantics['exact_primitives']),8)
        self.assertFalse(cover_semantics['full_route_optimality'])
        map_semantics=evidence['graph_map_route_semantics']
        self.assertTrue(map_semantics['current'])
        self.assertEqual(map_semantics['exact_routes'],report['graph_map_routes_proved'])
        self.assertEqual(map_semantics['exact_primitives'],report['graph_map_typed_primitives'])
        self.assertEqual(map_semantics['uniform_primitives'],report['graph_map_factorial_primitives'])
        self.assertEqual(map_semantics['cnf_primitives'],report['graph_map_cnf_primitives'])
        self.assertFalse(map_semantics['full_route_optimality'])
        from np.routing import approved_fallback, route_registry
        routes=route_registry()['routes']
        by_id={route['id']: (route['source'],route['target']) for route in routes}
        annotated={identifier: (cell['source'],cell['target']) for cell in atlas['cells']
                   for identifier in cell.get('lean_verified_exact_routes',[])}
        exact_routes={identifier
            for group in (route_semantics,graph_semantics,csp_semantics,subset_semantics,destination_semantics,
                          cover_semantics,map_semantics)
            for identifier in group['exact_routes']}
        exact_routes.update(identifier for component in evidence['components']
            if component['evidence']=='kernel_checked_component'
            for identifier in component.get('exact_route_consumers',[]))
        grid=set(atlas['selected_problems'])
        self.assertEqual(annotated,{identifier: by_id[identifier] for identifier in exact_routes
                                   if set(by_id[identifier])<=grid})
        registered=registry()
        missing=[r['id'] for r in routes if r['counting']=='bijective' and set(by_id[r['id']])<=grid and
                 r['id'] not in annotated and approved_fallback(r,registered)]
        self.assertEqual(missing,[])
        primitives={row['id']: row for row in atlas['primitives']}
        deletion_source=next(c for c in evidence['components'] if c['id']=='deletion-sat-source-routes')
        deletion_receipt=json.loads((ROOT/deletion_source['verification']).read_text(encoding='utf-8'))
        self.assertEqual(deletion_source['exact_route_consumers'],deletion_receipt['typed_route_ids'])
        self.assertEqual(len(deletion_source['exact_route_consumers']),51)
        self.assertTrue(set(deletion_source['theorems']) <= deletion_receipt['audited_declarations'].keys())
        self.assertTrue(all(identifier in annotated for identifier in deletion_receipt['typed_route_ids']))
        self.assertFalse(deletion_source['full_route_optimality'])
        components={c['id']:c for c in evidence['components']}
        set_cover=components['bounded-set-incidence-reductions']
        cover_receipt=json.loads((ROOT/set_cover['verification']).read_text(encoding='utf-8'))
        self.assertEqual(len(set_cover['primitive_consumers']),6)
        self.assertEqual(set_cover['exact_route_consumers'],cover_receipt['routes'])
        self.assertEqual(len(set_cover['exact_route_consumers']),36)
        self.assertTrue(set(cover_receipt['routes']) <= annotated.keys())
        minimum=components['bounded-set-fixed-budget-ilp-minimum']
        self.assertEqual(minimum['primitive_consumers'],['SC02-set-cover','SC02-hitting-set'])
        self.assertFalse(minimum['full_primitive_optimality'] or minimum['full_route_optimality'])
        guarded=components['bounded-set-guarded-ilp']
        self.assertEqual(guarded['primitive_consumers'],minimum['primitive_consumers'])
        self.assertTrue(set(guarded['theorems']) <= cover_receipt['audited_declarations'].keys())
        self.assertEqual(set(cover_receipt['replay']['budget_cases']),
                         {'constant_true','constant_false','active_budget','vacuous_budget'})
        self.assertFalse(guarded['full_primitive_optimality'] or guarded['full_route_optimality'])
        sparse=components['sparse-hitting-set-dense-count-capacity']
        self.assertEqual(sparse['primitive_consumers'],['SC02-hitting-set'])
        self.assertEqual(sparse['applicable_contracts'],['decision','exact','strict_division'])
        self.assertFalse(sparse['full_primitive_optimality'])
        from np.research.set_cover_ilp.verify_sparse import (
            BOUNDARY_THEOREMS, EXTREME_THEOREMS, RESOLVED_THEOREMS,
        )
        resolved=components['resolved-set-cover-ilp-bounds']
        resolved_receipt=json.loads((ROOT/resolved['verification']).read_text(encoding='utf-8'))
        self.assertEqual(set(resolved['theorems']),set(RESOLVED_THEOREMS))
        self.assertTrue(set(BOUNDARY_THEOREMS) <= resolved_receipt['audited_declarations'].keys())
        self.assertFalse(resolved.get('primitive_consumers') or resolved['full_route_optimality'])
        extreme=components['bounded-set-constant-count-contracts']
        self.assertEqual(set(extreme['theorems']),set(EXTREME_THEOREMS))
        self.assertTrue(set(EXTREME_THEOREMS) <= resolved_receipt['audited_declarations'].keys())
        self.assertFalse(extreme.get('primitive_consumers') or extreme['full_route_optimality'])
        from np.research.set_cover_ilp.verify_promotion import PROMOTED
        promotion=json.loads((ROOT/'results/coverage-promotion-routes.json').read_text(encoding='utf-8'))
        self.assertTrue(promotion['successful'])
        affected=[r for r in routes if PROMOTED.intersection(r['steps'])]
        self.assertEqual(promotion['routes'],[r['id'] for r in affected])
        self.assertEqual(promotion['replay']['strict_positive'],
                         sum(r['counting']=='constant_factor' for r in affected))
        for path, digest in promotion['sha256'].items():
            self.assertEqual(hashlib.sha256((ROOT/path).read_bytes()).hexdigest(),digest,path)
        from np.research.set_cover_ilp.deletion_routes import selected as coverage_deletion_routes
        coverage_deletion=components['bounded-set-to-graph-deletion']
        expected_routes=[r['id'] for r in coverage_deletion_routes(route_registry())]
        self.assertEqual(coverage_deletion['exact_route_consumers'],expected_routes)
        self.assertTrue(set(expected_routes) <= annotated.keys())
        self.assertFalse(coverage_deletion['full_route_optimality'])
        from np.research.pseudo_boolean.routes import STEPS as pb_steps, selected as pb_routes
        pb=components['pseudo-boolean-registered-exact-routes']
        pb_receipt=json.loads((ROOT/pb['verification']).read_text(encoding='utf-8'))
        self.assertEqual(pb['primitive_consumers'],list(pb_steps))
        self.assertEqual(pb['exact_route_consumers'],[r['id'] for r in pb_routes({'routes':routes})])
        self.assertEqual(pb_receipt['routes'],pb['exact_route_consumers'])
        self.assertTrue(set(pb_receipt['routes']) <= annotated.keys())
        self.assertTrue(set(pb['theorems']) <= pb_receipt['audited_declarations'].keys())
        cardinality_one=components['exactly-one-dense-ilp-fixed-coordinates']
        self.assertEqual(cardinality_one['primitive_consumers'],['C02','K25-ilp-subset-sum'])
        self.assertFalse(cardinality_one['full_primitive_optimality'] or cardinality_one['full_route_optimality'])
        from np.research.quadratic.routes import selected as quadratic_routes
        quadratic=components['quadratic-registered-exact-routes']
        quadratic_receipt=json.loads((ROOT/quadratic['verification']).read_text(encoding='utf-8'))
        self.assertEqual(quadratic['primitive_consumers'],['C05'])
        self.assertEqual(quadratic['exact_route_consumers'],[r['id'] for r in quadratic_routes({'routes':routes})])
        self.assertEqual(quadratic_receipt['routes'],quadratic['exact_route_consumers'])
        self.assertTrue(set(quadratic_receipt['routes']) <= annotated.keys())
        frontier=components['quadratic-independent-product-layout']
        self.assertTrue(set(quadratic['theorems']+frontier['theorems']) <=
                        quadratic_receipt['audited_declarations'].keys())
        self.assertFalse(frontier['full_primitive_optimality'] or frontier['full_route_optimality'])
        self.assertIn(frontier['id'],primitives['C05']['lean_scoped_components'])
        comparisons=quadratic_receipt['replay']['exhaustive']
        self.assertEqual(comparisons['profiles'],comparisons['completed_targets'])
        self.assertGreater(min(comparisons[k] for k in ('compact_cheaper','equal_payload','compact_larger')),0)
        from np.research.quadratic import registered_sat_qubo
        forward_qubo=components['sat-qubo-normalized-witnesses']
        qubo_report=json.loads((ROOT/forward_qubo['verification']).read_bytes())
        expected_qubo=[r['id'] for r in registered_sat_qubo.selected(registry(),{'routes':routes})]
        self.assertTrue(qubo_report['successful'])
        self.assertEqual(forward_qubo['primitive_consumers'],['C04-sat','C04-3sat'])
        self.assertEqual(forward_qubo['exact_route_consumers'],expected_qubo)
        self.assertEqual(qubo_report['routes'],expected_qubo)
        self.assertEqual((len(expected_qubo),len(set(expected_qubo)&annotated.keys())),(36,34))
        self.assertEqual(qubo_report['replay']['direct']['profiles'],182)
        self.assertEqual(qubo_report['replay']['exact']['profiles'],120)
        for component_id in ('sat-qubo-normalized-witnesses','sat-qubo-fixed-or-penalty-minimum',
                             'qubo-fixed-energy-storage-minimum','sat-qubo-binary-prefix-helper-minimum'):
            component=components[component_id]
            qubo_evidence=json.loads((ROOT/component['verification']).read_bytes())
            self.assertTrue(qubo_evidence['successful'])
            self.assertTrue(set(component['theorems']) <= qubo_evidence['audited_declarations'].keys())
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        from np.optimality.proof_reuse import current_focused_receipt
        from np.research.pseudo_boolean.sat_ilp_routes import selected as sat_ilp_routes
        from np.research.pseudo_boolean.verify_sat_ilp_routes import PROOFS as ILP_PROOFS
        direct_ilp=components['sat-ilp-registered-exact-routes']
        fields=components['sat-ilp-fixed-row-fields']
        ilp_receipt=current_focused_receipt(direct_ilp['verification'],ILP_PROOFS)
        self.assertIsNotNone(ilp_receipt)
        expected_ilp=[r['id'] for r in sat_ilp_routes(registry(),{'routes':routes})]
        self.assertEqual(direct_ilp['exact_route_consumers'],expected_ilp)
        self.assertEqual(ilp_receipt['routes'],expected_ilp)
        self.assertEqual((len(expected_ilp),len(set(expected_ilp)&annotated.keys())),(20,18))
        for stats in ilp_receipt['replay'].values():
            self.assertEqual(stats['profiles'],stats['completed_targets'])
            self.assertGreater(stats['forward_pairs'],0)
        self.assertEqual(fields['theorems'],[ILP_PROOFS[-1]])
        self.assertFalse(fields['full_primitive_optimality'] or fields['full_route_optimality'])
        from np.research.hamiltonian_ports.verify import PRIMITIVES as PORTS, PROOFS as PORT_PROOFS
        traversal=components['hamiltonian-guarded-row-traversal']
        slot_costs=components['hamiltonian-signed-slot-arcs']
        port=current_focused_receipt(traversal['verification'],PORT_PROOFS)
        self.assertIsNotNone(port)
        self.assertEqual(port['replay']['complete_targets'],port['replay']['registered_profiles'])
        self.assertGreater(min(port['replay'][key] for key in
            ('permutation_inventories','raw_strict_profiles','registered_strict_profiles','corruption_rejections',
             'lean_splice_words','lean_label_layouts')),0)
        for component in (traversal,slot_costs):
            self.assertEqual(component['primitive_consumers'],PORTS)
            self.assertNotIn('exact_route_consumers',component)
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        self.assertEqual(slot_costs['lower_bounds'],{'mandatory_arcs':7,'optional_arcs':8})
        from np.research.hamiltonian_ports import registered_sat_ports, verify_port_sizes, verify_sat_ports
        hamiltonian_exact=components['sat-hamiltonian-numbered-exact']
        hamiltonian_decision=components['sat-hamiltonian-numbered-decision']
        hamiltonian_size=components['sat-hamiltonian-numbered-port-size']
        numbered=current_focused_receipt(verify_sat_ports.RECEIPT,verify_sat_ports.PROOFS)
        self.assertIsNotNone(numbered)
        self.assertEqual(hamiltonian_exact['primitive_consumers'],numbered['replay']['exact_primitives'])
        self.assertEqual(hamiltonian_decision['primitive_consumers'],numbered['replay']['decision_primitives'])
        self.assertEqual(set(hamiltonian_exact['primitive_consumers']+hamiltonian_decision['primitive_consumers']),set(PORTS))
        self.assertEqual(numbered['replay']['profiles'],numbered['replay']['complete_python_targets'])
        self.assertGreater(min(numbered['replay'][key] for key in ('lean_forward_pairs','strict_profiles')),0)
        checked_sizes=current_focused_receipt(verify_port_sizes.RECEIPT,verify_port_sizes.PROOFS)
        self.assertIsNotNone(checked_sizes)
        self.assertIn('NPFormal.SatPortSizes.live_exact_sizes',hamiltonian_size['theorems'])
        self.assertEqual(checked_sizes['compared_profiles'],numbered['replay']['profiles'])
        sat_cycles=components['sat-hamiltonian-registered-exact-routes']
        expected_cycles=[r['id'] for r in registered_sat_ports.selected(registry(),{'routes':routes})]
        self.assertEqual(sat_cycles['exact_route_consumers'],expected_cycles)
        self.assertEqual((len(expected_cycles),len(set(expected_cycles)&annotated.keys())),(70,66))
        for component in (hamiltonian_exact,hamiltonian_decision,hamiltonian_size,sat_cycles):
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        from np.research.hamiltonian_ports import registered_sat_suffixes, verify_registered_sat_suffixes
        suffixes=components['sat-cycle-registered-exact-suffixes']
        dominance=components['sat-undirected-direct-split-dominance']
        audited=current_focused_receipt(verify_registered_sat_suffixes.RECEIPT,dominance['theorems'])
        self.assertIsNotNone(audited)
        expected_suffixes=[r['id'] for r in registered_sat_suffixes.selected(registry(),{'routes':routes})]
        self.assertEqual(suffixes['exact_route_consumers'],expected_suffixes)
        self.assertEqual((len(expected_suffixes),len(set(expected_suffixes)&annotated.keys())),(226,214))
        self.assertEqual(audited['routes'],expected_suffixes)
        self.assertIn('NPFormal.SatCycleSuffixes.direct_dominates_split',dominance['theorems'])
        self.assertGreater(min(audited['replay'][key] for key in
            ('complete_yes','complete_no','lean_pairs','tsp_size_only')),0)
        for component in (suffixes,dominance):
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        from np.research.hamiltonian_ports import verify_prefix_dominance
        prefix=current_focused_receipt(verify_prefix_dominance.RECEIPT,verify_prefix_dominance.PROOFS)
        self.assertIsNotNone(prefix)
        self.assertEqual(prefix['replay']['complete_targets'],2*prefix['replay']['profiles'])
        self.assertGreater(prefix['replay']['strict'],0)
        from np.research.cuts.routes import selected as cut_routes
        cut=components['cut-registered-exact-routes']
        cut_receipt=json.loads((ROOT/cut['verification']).read_text(encoding='utf-8'))
        self.assertEqual(cut['primitive_consumers'],['K25-cut-ilp'])
        self.assertEqual(cut_receipt['routes'],[r['id'] for r in cut_routes({'routes':routes})])
        self.assertEqual(cut['exact_route_consumers'],cut_receipt['routes'])
        self.assertTrue(set(cut_receipt['routes']) <= annotated.keys())
        cut_min=components['cut-independent-edge-layout']
        self.assertEqual(cut_min['applicable_contracts'],['decision','exact'])
        self.assertTrue(set(cut['theorems']+cut_min['theorems']) <= cut_receipt['audited_declarations'].keys())
        self.assertFalse(cut_min['full_primitive_optimality'] or cut_min['full_route_optimality'])
        self.assertIn(cut_min['id'],primitives['K25-cut-ilp']['lean_scoped_components'])
        counted=cut_receipt['replay']['exhaustive']
        self.assertEqual(counted['one_edge_example'],[2,2,3])
        self.assertGreater(counted['noninteger_factors'],0)
        self.assertGreater(counted['nonuniform_fibers'],0)
        from np.research.cuts import registered_sat_cut
        sat_cut=components['sat-cut-registered-witnesses']
        sat_cut_receipt=json.loads((ROOT/sat_cut['verification']).read_bytes())
        expected_cut=[r['id'] for r in registered_sat_cut.selected(registry(),{'routes':routes})]
        self.assertTrue(sat_cut_receipt['successful'])
        self.assertEqual(sat_cut['primitive_consumers'],['K25-cut-sat','K25-cut-3sat'])
        self.assertEqual(sat_cut['exact_route_consumers'],expected_cut)
        self.assertEqual(sat_cut_receipt['routes'],expected_cut)
        self.assertEqual((len(expected_cut),len(set(expected_cut)&annotated.keys())),(36,34))
        self.assertEqual(sat_cut_receipt['replay']['direct']['profiles'],194)
        self.assertEqual(sat_cut_receipt['replay']['compact']['profiles'],194)
        self.assertEqual(sat_cut_receipt['replay']['exact']['profiles'],119)
        self.assertEqual(sat_cut_receipt['replay']['sampled_word_profiles'],dict(direct=2,compact=0,exact=2))
        decreases=sat_cut_receipt['replay']['decreases']
        self.assertGreater(min(decreases[k] for k in ('strict_vertices','strict_edges','independent')),0)
        for component_id in ('sat-cut-registered-witnesses','signed-cut-common-division',
                             'cut-independent-clone-paths','sat-cut-simple-graphs'):
            component=components[component_id]
            cut_evidence=json.loads((ROOT/component['verification']).read_bytes())
            self.assertTrue(set(component['theorems']) <= cut_evidence['audited_declarations'].keys())
            self.assertEqual(component['applicable_contracts'],['exact'])
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        from np.optimality.proof_reuse import current_focused_receipt
        from np.research.cuts.verify_one_path_counts import PROOFS as ONE_PATH, examples, ternary_example
        one_path=current_focused_receipt('results/cut-one-path-counts-lean.json',ONE_PATH)
        self.assertIsNotNone(one_path)
        self.assertEqual(one_path['cases'],list(examples()))
        self.assertEqual(one_path['ternary'],ternary_example())
        self.assertEqual((one_path['ternary']['source_count'],one_path['ternary']['target_count']),(7,2944))
        cut_division=components['cut-odd-clique-strict-division']
        self.assertEqual(cut_division['applicable_contracts'],['strict_division'])
        self.assertFalse(cut_division['primitive_consumers'])
        self.assertFalse(cut_division['full_primitive_optimality'] or cut_division['full_route_optimality'])
        division_receipt=json.loads((ROOT/cut_division['verification']).read_text(encoding='utf-8'))
        self.assertTrue(set(cut_division['theorems']) <= division_receipt['audited_declarations'].keys())
        self.assertEqual(division_receipt['replay']['divisors'],[3,7,13])
        self.assertGreater(division_receipt['replay']['complete_targets'],0)
        self.assertGreater(division_receipt['replay']['rejected'],0)
        from np.research.cuts.division_routes import guarded_routes
        guarded=components['cut-odd-clique-guarded-routes']
        conditional=[r | {'steps':list(r['steps'])} for r in guarded_routes()]
        guarded_receipt=json.loads((ROOT/guarded['verification']).read_text(encoding='utf-8'))
        self.assertEqual(guarded['conditional_count_routes'],conditional)
        self.assertEqual(guarded_receipt['conditional_routes'],conditional)
        self.assertTrue(set(guarded['theorems']) <= guarded_receipt['audited_declarations'].keys())
        self.assertEqual(guarded['applicable_contracts'],['strict_division'])
        self.assertEqual(guarded_receipt['replay']['profiles'],2*len(conditional))
        conditional_cells={(r['source'],r['target']):r['id'] for r in conditional}
        for cell in atlas['cells']:
            conditional_id=conditional_cells.get((cell['source'],cell['target']))
            self.assertEqual(cell.get('lean_verified_conditional_count_routes'),
                             [conditional_id] if conditional_id else None)
        from np.research.maxsat.routes import STEPS as maxsat_steps, selected as maxsat_routes
        maxsat=components['maxsat-registered-exact-routes']
        maxsat_receipt=json.loads((ROOT/maxsat['verification']).read_text(encoding='utf-8'))
        self.assertEqual(maxsat['primitive_consumers'],list(maxsat_steps))
        self.assertEqual(maxsat['exact_route_consumers'],
                         [r['id'] for r in maxsat_routes({'routes':routes})])
        self.assertEqual(maxsat_receipt['routes'],maxsat['exact_route_consumers'])
        self.assertTrue(set(maxsat_receipt['routes']) <= annotated.keys())
        self.assertEqual(len(maxsat_receipt['routes']),44)
        maxsat_min=components['maxsat-fixed-clause-tape']
        self.assertTrue(set(maxsat['theorems']+maxsat_min['theorems']) <=
                        maxsat_receipt['audited_declarations'].keys())
        self.assertFalse(maxsat_min['full_primitive_optimality'] or maxsat_min['full_route_optimality'])
        compact_counts=maxsat_receipt['replay']['exhaustive']
        self.assertGreater(compact_counts['smaller_threshold_fields'],0)
        self.assertLess(compact_counts['attains_pointwise_cutoff'],compact_counts['profiles'])
        from np.research.maxsat import outgoing_routes, verify_outgoing
        outgoing=components['maxsat-outgoing-exact']
        cube_minima=components['maxsat-free-cube-minima']
        precision=components['maxsat-accumulator-precision']
        outgoing_report=current_focused_receipt(verify_outgoing.RECEIPT,
            outgoing['theorems']+cube_minima['theorems']+precision['theorems'])
        expected_outgoing=[r['id'] for r in outgoing_routes.selected(registry(),{'routes':routes})]
        self.assertIsNotNone(outgoing_report)
        self.assertEqual((len(expected_outgoing),len(set(expected_outgoing)&annotated.keys())),(94,86))
        self.assertEqual(outgoing['exact_route_consumers'],expected_outgoing)
        self.assertEqual(outgoing_report['routes'],expected_outgoing)
        self.assertEqual(outgoing_report['direct_variants'],list(outgoing_routes.STEPS))
        self.assertEqual(outgoing_report['replay']['direct']['profiles'],460)
        self.assertEqual(outgoing_report['replay']['tagged'],dict(profiles=7,pairs=254))
        self.assertGreater(outgoing_report['replay']['routes']['complete'],0)
        for branch in ('free','threshold','hard_empty','over_budget','inactive','active'):
            self.assertGreater(outgoing_report['replay']['direct'][branch],0)
        for component in (outgoing,cube_minima,precision):
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        from np.research.tsp import verify_sorted_tour
        tsp_mask=components['tsp-sorted-tour-mask']
        tsp_width=components['tsp-degree-two-weight-precision']
        tour_audit=current_focused_receipt(verify_sorted_tour.RECEIPT,tsp_mask['theorems']+tsp_width['theorems'])
        self.assertIsNotNone(tour_audit)
        self.assertEqual(tour_audit['replay']['tours'],684)
        self.assertEqual(tour_audit['replay']['degree_profiles'],78)
        self.assertEqual(tour_audit['replay']['complete_target_profiles'],36)
        self.assertGreater(tour_audit['replay']['smaller_word_width'],0)
        self.assertGreater(tour_audit['replay']['attained_maximum'],0)
        tsp_decoder=components['tsp-connected-mask-witnesses']
        tsp_reach=components['tsp-bounded-frontier-semantics']
        tsp_degree=components['tsp-exact-degree-prefix']
        tsp_degree_min=components['tsp-exact-two-retained-port-minima']
        tsp_arithmetic=components['tsp-guarded-arithmetic-suffix']
        tsp_rounds=components['tsp-synchronous-degree-two-round-minimum']
        decoder_audit=current_focused_receipt(tsp_decoder['verification'],tsp_decoder['theorems']+tsp_reach['theorems'])
        self.assertIsNotNone(decoder_audit)
        self.assertEqual(decoder_audit['replay']['masks'],1116)
        self.assertEqual(decoder_audit['replay']['complete_count_checks'],36)
        self.assertGreater(decoder_audit['replay']['disconnected_degree_two_masks'],0)
        self.assertGreater(decoder_audit['replay']['over_budget_tours'],0)
        arithmetic_audit=current_focused_receipt(tsp_arithmetic['verification'],tsp_arithmetic['theorems'])
        self.assertIsNotNone(arithmetic_audit)
        self.assertEqual(arithmetic_audit['replay']['production_clause_tapes'],210)
        self.assertGreater(arithmetic_audit['replay']['active_profiles'],0)
        self.assertGreater(arithmetic_audit['replay']['vacuous_profiles'],0)
        rounds_audit=current_focused_receipt(tsp_rounds['verification'],tsp_rounds['theorems'])
        self.assertIsNotNone(rounds_audit)
        self.assertGreater(rounds_audit['replay']['profiles'],rounds_audit['replay']['fully_reached'])
        self.assertEqual(tsp_rounds['lower_bounds'],tsp_rounds['upper_bounds'])
        degree_audit=current_focused_receipt(tsp_degree['verification'],tsp_degree['theorems'])
        self.assertIsNotNone(degree_audit)
        self.assertEqual(degree_audit['replay']['profiles'],48)
        self.assertIsNotNone(current_focused_receipt(tsp_degree_min['verification'],tsp_degree_min['theorems']))
        self.assertEqual(tsp_degree_min['applicable_contracts'],['decision','exact'])
        for component in (tsp_mask,tsp_width,tsp_decoder,tsp_reach,tsp_degree,tsp_degree_min,tsp_arithmetic,tsp_rounds):
            self.assertFalse(component.get('exact_route_consumers'))
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        from np.research.tsp.registered_routes import selected as tsp_routes
        tsp_registered=components['tsp-registered-exact-routes']
        tsp_audit=current_focused_receipt(tsp_registered['verification'],tsp_registered['theorems'])
        self.assertIsNotNone(tsp_audit)
        self.assertEqual(tsp_registered['exact_route_consumers'],[r['id'] for r in tsp_routes(registry(),{'routes':routes})])
        self.assertEqual(len(tsp_registered['exact_route_consumers']),47)
        self.assertEqual(tsp_audit['replay']['routes']['positive'],47)
        self.assertEqual(tsp_audit['replay']['routes']['negative'],47)
        self.assertEqual(len(set(tsp_registered['exact_route_consumers']) & annotated.keys()),43)
        self.assertFalse(tsp_registered['full_primitive_optimality'] or tsp_registered['full_route_optimality'])
        tsp_compact=components['tsp-compact-cnf-reference']
        compact_audit=current_focused_receipt(tsp_compact['verification'],tsp_compact['theorems'])
        self.assertIsNotNone(compact_audit)
        self.assertEqual(compact_audit['replay']['profiles'],22)
        self.assertEqual(compact_audit['replay']['strictly_smaller'],18)
        self.assertFalse(tsp_compact['primitive_consumers'] or tsp_compact['full_primitive_optimality'])
        sm08=components['x3c-packing-saturation']
        sm08_audit=current_focused_receipt(sm08['verification'],sm08['theorems'])
        self.assertIsNotNone(sm08_audit)
        self.assertEqual(sm08['primitive_consumers'],['SM08'])
        self.assertEqual(sm08_audit['replay'],dict(profiles=37,witness_pairs=18,positive=16,negative=21))
        self.assertEqual(sm08['lower_bounds'],sm08['upper_bounds'])
        self.assertFalse(sm08['full_primitive_optimality'])
        adapters=components['shape-preserving-identities-and-inclusions']
        adapter_audit=current_focused_receipt(adapters['verification'],adapters['theorems'])
        self.assertIsNotNone(adapter_audit)
        self.assertEqual(set(adapter_audit['replay']),set(adapters['primitive_consumers']))
        self.assertTrue(all(row['positive'] and row['negative'] for row in adapter_audit['replay'].values()))
        list_anchors=components['list-coloring-precoloring-anchors']
        list_audit=current_focused_receipt(list_anchors['verification'],list_anchors['theorems'])
        self.assertIsNotNone(list_audit)
        self.assertEqual(list_anchors['primitive_consumers'],['GM03'])
        self.assertEqual(list_audit['replay'],dict(profiles=133,witness_pairs=257,positive=100,negative=33))
        self.assertEqual(list_anchors['lower_bounds'],list_anchors['upper_bounds'])
        self.assertFalse(list_anchors['full_primitive_optimality'])
        from np.research.steiner.outgoing_routes import selected as steiner_outgoing_routes
        steiner_outgoing=components['steiner-outgoing-exact-routes']
        steiner_audit=current_focused_receipt(steiner_outgoing['verification'],steiner_outgoing['theorems'])
        self.assertIsNotNone(steiner_audit)
        expected_steiner=[r['id'] for r in steiner_outgoing_routes(registry(),{'routes':routes})]
        self.assertEqual(steiner_outgoing['exact_route_consumers'],expected_steiner)
        self.assertEqual((len(expected_steiner),len(set(expected_steiner)&annotated.keys())),(47,43))
        self.assertEqual(steiner_audit['replay']['routes']['positive'],47)
        self.assertEqual(steiner_audit['replay']['routes']['negative'],47)
        self.assertEqual(steiner_audit['replay']['direct']['complete'],52)
        self.assertGreater(steiner_audit['replay']['direct']['disconnected_terminals'],0)
        self.assertFalse(steiner_outgoing['full_primitive_optimality'] or steiner_outgoing['full_route_optimality'])
        steiner_rounds=components['steiner-synchronous-frontier-round-minimum']
        steiner_depth_audit=current_focused_receipt(steiner_rounds['verification'],steiner_rounds['theorems'])
        self.assertIsNotNone(steiner_depth_audit)
        self.assertEqual(steiner_rounds['lower_bounds'],steiner_rounds['upper_bounds'])
        self.assertGreater(steiner_depth_audit['replay']['rejecting_depths'],0)
        from np.research.steiner.routes import PRIMITIVE as steiner_primitive, selected as steiner_routes
        steiner=components['steiner-registered-exact-routes']
        steiner_receipt=json.loads((ROOT/steiner['verification']).read_text(encoding='utf-8'))
        self.assertEqual(steiner['primitive_consumers'],[steiner_primitive])
        self.assertEqual(steiner['exact_route_consumers'],
                         [r['id'] for r in steiner_routes({'routes':routes})])
        self.assertEqual(steiner_receipt['routes'],steiner['exact_route_consumers'])
        self.assertTrue(set(steiner_receipt['routes']) <= annotated.keys())
        self.assertEqual(len(steiner_receipt['routes']),23)
        steiner_min=components['steiner-uniform-penalty-minimum']
        self.assertTrue(set(steiner['theorems']+steiner_min['theorems']) <=
                        steiner_receipt['audited_declarations'].keys())
        self.assertFalse(steiner_min['full_primitive_optimality'] or steiner_min['full_route_optimality'])
        steiner_cases=steiner_receipt['replay']['exhaustive']
        self.assertGreater(steiner_cases['smaller_payloads'],0)
        self.assertEqual(steiner_cases['positive_weak_penalty_gaps'],15)
        one_element=components['steiner-single-element-count-recovery']
        one_receipt=json.loads((ROOT/one_element['verification']).read_text(encoding='utf-8'))
        self.assertEqual(one_element['applicable_contracts'],['decision','exact','strict_division'])
        self.assertTrue(set(one_element['theorems']) <= one_receipt['audited_declarations'].keys())
        self.assertEqual(one_receipt['replay']['profiles'],63)
        self.assertEqual(one_receipt['replay']['payload_savings'],63)
        self.assertGreater(one_receipt['replay']['strict_profiles'],0)
        self.assertGreater(one_receipt['replay']['unit_profiles'],0)
        self.assertFalse(one_element['full_primitive_optimality'] or one_element['full_route_optimality'])
        from np.research.color_tables.routes import STEPS as color_steps, selected as color_routes
        colors=components['color-table-registered-exact-routes']
        colors_receipt=json.loads((ROOT/colors['verification']).read_text(encoding='utf-8'))
        self.assertEqual(colors['primitive_consumers'],list(color_steps))
        self.assertEqual(colors['exact_route_consumers'],
                         [r['id'] for r in color_routes({'routes':routes})])
        self.assertEqual(colors_receipt['routes'],colors['exact_route_consumers'])
        self.assertEqual(len(colors_receipt['routes']),48)
        self.assertTrue(set(colors_receipt['routes']) <= annotated.keys())
        color_min=components['color-table-local-minimum']
        self.assertTrue(set(colors['theorems']+color_min['theorems']) <=
                        colors_receipt['audited_declarations'].keys())
        self.assertFalse(color_min['full_primitive_optimality'] or color_min['full_route_optimality'])
        color_cases=colors_receipt['replay']['exhaustive']
        self.assertEqual(color_cases['profiles'],4782)
        self.assertGreater(color_cases['shrinking'],color_cases['deleted_tables'])
        self.assertGreater(color_cases['unary_tables'],0)
        self.assertGreater(color_cases['nullary_tables'],0)
        from np.research.color_tables import palette_count_routes, registered_sat_palette
        palette=components['sat-palette-registered-routes']
        palette_receipt=json.loads((ROOT/palette['verification']).read_bytes())
        expected_palette=[r['id'] for r in registered_sat_palette.selected(registry(),{'routes':routes})]
        self.assertEqual(palette['primitive_consumers'],['GM01-sat','GM01-3sat','GM02'])
        self.assertEqual(palette_receipt['routes'],expected_palette)
        self.assertEqual(palette['exact_route_consumers'],expected_palette)
        self.assertEqual((len(expected_palette),len(set(expected_palette)&annotated.keys())),(72,68))
        self.assertEqual(palette_receipt['replay']['direct']['profiles'],202)
        self.assertEqual(palette_receipt['replay']['exact']['profiles'],240)
        layout=components['sat-palette-output-rail-and-trim']
        self.assertEqual(layout['lower_bounds'],{'relation_and_output_edges':10})
        layout_receipt=json.loads((ROOT/layout['verification']).read_bytes())
        self.assertEqual(layout_receipt['replay'],dict(profiles=99,exact_witnesses=327,labeled_witnesses=1962))
        normalized=components['sat-palette-normalized-color-routes']
        labeled=components['sat-palette-labeled-color-routes']
        count_receipt=json.loads((ROOT/labeled['verification']).read_bytes())
        expected_exact=[r['id'] for r in palette_count_routes.selected(registry(),{'routes':routes})]
        expected_labeled=[r['id'] for r in palette_count_routes.selected(registry(),{'routes':routes},counted=True)]
        self.assertEqual(normalized['exact_route_consumers'],expected_exact)
        self.assertEqual(labeled['uniform_count_route_consumers'],expected_labeled)
        self.assertEqual(count_receipt['routes'],expected_exact)
        self.assertEqual(count_receipt['counted_routes'],expected_labeled)
        self.assertEqual((len(expected_exact),len(expected_labeled)),(74,74))
        labels_in_grid={r for cell in atlas['cells'] for r in cell.get('lean_verified_uniform_count_routes',[])}
        self.assertEqual(len(set(expected_labeled)&labels_in_grid),70)
        self.assertEqual(labeled['uniform_factor'],6)
        self.assertEqual(count_receipt['replay']['exact']['profiles'],246)
        self.assertEqual(count_receipt['replay']['counted']['profiles'],246)
        from np.research.color_tables.verify_palette_helper_bound import PROOFS as HELPER_PROOFS, independent_census
        helper=current_focused_receipt('results/sat-palette-helper-bound-lean.json',HELPER_PROOFS)
        self.assertIsNotNone(helper)
        replayed=independent_census()
        replayed['surviving_wrong_word_histogram']={str(k):v for k,v in replayed['surviving_wrong_word_histogram'].items()}
        self.assertEqual(helper['replay'],replayed)
        self.assertEqual(helper['replay']['representative_choices'],729)
        self.assertNotIn('0',helper['replay']['surviving_wrong_word_histogram'])
        for component_id in ('sat-palette-registered-routes','sat-palette-or-fixed-word-minimum',
                             'sat-palette-output-rail-and-trim','sat-palette-color-permutations',
                             'sat-palette-normalized-color-routes','sat-palette-labeled-color-routes'):
            component=components[component_id]
            palette_evidence=json.loads((ROOT/component['verification']).read_bytes())
            self.assertTrue(set(component['theorems']) <= palette_evidence['audited_declarations'].keys())
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        from np.research.triples.routes import STEPS as triple_steps, selected as triple_routes
        triples=components['triple-registered-exact-routes']
        triples_receipt=json.loads((ROOT/triples['verification']).read_text(encoding='utf-8'))
        self.assertEqual(triples['primitive_consumers'],list(triple_steps))
        self.assertEqual(triples['exact_route_consumers'],
                         [r['id'] for r in triple_routes({'routes':routes})])
        self.assertEqual(triples_receipt['routes'],triples['exact_route_consumers'])
        self.assertEqual(len(triples_receipt['routes']),136)
        triple_cells={identifier:by_id[identifier] for identifier in triples_receipt['routes']}
        in_grid={identifier for identifier, endpoints in triple_cells.items() if set(endpoints)<=grid}
        self.assertEqual(len(in_grid),90)
        self.assertEqual(in_grid, triple_cells.keys() & annotated.keys())
        self.assertEqual({source for identifier, (source, _) in triple_cells.items() if identifier not in in_grid},
                         {'normalized-nae-3sat','normalized-positive-nae-3sat'})
        triple_min=components['triple-independent-no-aux-minimum']
        self.assertTrue(set(triples['theorems']+triple_min['theorems']) <=
                        triples_receipt['audited_declarations'].keys())
        self.assertFalse(triple_min['full_primitive_optimality'] or triple_min['full_route_optimality'])
        self.assertEqual(triples_receipt['replay']['exhaustive']['five_vertex_guards'],4)
        self.assertGreater(triples_receipt['replay']['exhaustive']['repeated_guards'],0)
        width=components['triple-projected-width-minimum']
        self.assertEqual(width['applicable_contracts'],['decision','exact','strict_division'])
        self.assertFalse(width['full_primitive_optimality'] or width['full_route_optimality'])
        triple_compact=components['triple-aliased-compact-emission']
        compact_triple_receipt=json.loads((ROOT/triple_compact['verification']).read_text(encoding='utf-8'))
        self.assertTrue(set(triple_compact['theorems']) <= compact_triple_receipt['audited_declarations'].keys())
        compact_cases=compact_triple_receipt['replay']['exhaustive']
        self.assertEqual(compact_cases['profiles'],958)
        self.assertGreater(compact_cases['smaller_clauses'],0)
        self.assertGreater(compact_cases['disappearing_tapes'],0)
        from np.research.nae_reverse.routes import (
            EXACT as nae_exact, RAW as nae_raw, selected as nae_routes, selected_counted as nae_counted,
        )
        nae=components['nae-reverse-registered-routes']
        nae_receipt=json.loads((ROOT/nae['verification']).read_text(encoding='utf-8'))
        self.assertEqual(nae['primitive_consumers'],[*nae_exact,*nae_raw])
        self.assertEqual(nae['exact_route_consumers'],[r['id'] for r in nae_routes({'routes':routes})])
        self.assertEqual(nae['uniform_count_route_consumers'],
                         [r['id'] for r in nae_counted({'routes':routes})])
        self.assertEqual(nae_receipt['routes'],nae['exact_route_consumers'])
        self.assertEqual(nae_receipt['counted_routes'],nae['uniform_count_route_consumers'])
        self.assertEqual(len(nae_receipt['routes']),28)
        self.assertEqual(len(nae_receipt['counted_routes']),28)
        full_uniform={identifier for component in evidence['components']
                      if component['evidence']=='kernel_checked_component'
                      for identifier in component.get('uniform_count_route_consumers',[])}
        grid_uniform={identifier:(cell['source'],cell['target']) for cell in atlas['cells']
                      for identifier in cell.get('lean_verified_uniform_count_routes',[])}
        self.assertEqual(grid_uniform,{identifier:by_id[identifier] for identifier in full_uniform
                                       if set(by_id[identifier])<=grid})
        ranked_uniform={r['id'] for r in routes if r['counting']=='constant_factor' and set(by_id[r['id']])<=grid}
        self.assertEqual(set(grid_uniform),ranked_uniform)
        counted=components['ranked-registered-strict-count-routes']
        counted_audit=current_focused_receipt(counted['verification'],counted['theorems'])
        self.assertIsNotNone(counted_audit)
        self.assertEqual(counted['uniform_count_route_consumers'],counted_audit['routes'])
        self.assertEqual(len(counted_audit['routes']),49)
        self.assertEqual(counted_audit['replay']['positive'],49)
        self.assertEqual(counted_audit['replay']['negative'],49)
        self.assertFalse(counted['full_primitive_optimality'] or counted['full_route_optimality'])
        self.assertEqual(len(set(nae_receipt['counted_routes']) & grid_uniform.keys()),26)
        nae_min=components['nae-short-terminal-emission']
        self.assertTrue(set(nae['theorems']+nae_min['theorems']) <=
                        nae_receipt['audited_declarations'].keys())
        self.assertEqual(nae['strict_factor'],2)
        self.assertFalse(nae_min['full_primitive_optimality'] or nae_min['full_route_optimality'])
        self.assertGreater(nae_receipt['replay']['exhaustive']['variable_savings'],0)
        self.assertEqual(3*nae_receipt['replay']['exhaustive']['variable_savings'],
                         nae_receipt['replay']['exhaustive']['triple_savings'])
        terminal_lean=json.loads((ROOT/'results/nae-terminal-lean.json').read_bytes())
        terminal_uniform=json.loads((ROOT/'results/nae-terminal-uniform.json').read_bytes())
        for terminal in (terminal_lean,terminal_uniform):
            self.assertTrue(terminal['successful'])
            for path,digest in terminal['sha256'].items():
                self.assertEqual(hashlib.sha256((ROOT/path).read_bytes()).hexdigest(),digest,path)
        self.assertIn('NPFormal.NaeExactMinimum.four_triples_minimum',terminal_lean['audited_declarations'])
        all_width = components['nae-uniform-width-bound']
        self.assertEqual(all_width['lower_bounds']['uniform_triples_for_k_at_least_three'], 'k+1')
        self.assertEqual(all_width['applicable_contracts'], ['exact', 'strict_division'])
        self.assertFalse(all_width['full_primitive_optimality'] or all_width['full_route_optimality'])
        self.assertNotIn('scoped_route_cells', all_width)
        for name in ('direction', 'minimum', 'arbitrarySignals', 'pinned', 'raw', 'sharpCount'):
            self.assertIn('NaeWidth.' + name, all_width['theorems'])
        isolated_nae=components['nae-retained-or-minimum']
        self.assertIn('NPFormal.NaeWidthMinimum.uniform_lower_bound',isolated_nae['theorems'])
        self.assertTrue(set(isolated_nae['theorems']) <= terminal_lean['audited_declarations'].keys())
        self.assertFalse(isolated_nae['full_primitive_optimality'] or isolated_nae['full_route_optimality'])
        self.assertEqual(terminal_lean['chain_widths'],list(range(2,9)))
        self.assertEqual(terminal_lean['chain_checked_fibers'],508)
        self.assertEqual(terminal_uniform['minimum_for_any_positive_uniform_factor'],4)
        self.assertEqual(terminal_uniform['anchored_exact_fibers'],[0]+[1]*7)
        self.assertEqual(terminal_uniform['raw_factor_two_fibers'],[0]+[2]*7)
        self.assertEqual(set(terminal_uniform['anchored_decision_fibers'][1:]),{1,2})
        from np.research.nae_reverse.positive_routes import selected as positive_nae_routes
        from np.research.nae_reverse.positive_routes import selected_counted as positive_nae_counted
        positive_nae=components['positive-nae-registered-routes']
        anchor=components['positive-nae-unique-phase-anchor']
        positive_nae_report=json.loads((ROOT/positive_nae['verification']).read_bytes())
        anchor_report=json.loads((ROOT/anchor['verification']).read_bytes())
        expected_nae_exact=[r['id'] for r in positive_nae_routes({'routes':routes})]
        expected_nae_counted=[r['id'] for r in positive_nae_counted({'routes':routes})]
        self.assertEqual(positive_nae['exact_route_consumers'],expected_nae_exact)
        self.assertEqual(positive_nae['uniform_count_route_consumers'],expected_nae_counted)
        self.assertEqual((len(expected_nae_exact),len(expected_nae_counted)),(30,30))
        self.assertEqual(len(set(expected_nae_counted) & grid_uniform.keys()),28)
        self.assertEqual(positive_nae_report['replay']['exhaustive']['profiles'],8904)
        self.assertEqual(positive_nae_report['replay']['exhaustive']['strict_example'],[3,6])
        self.assertEqual(anchor['upper_bounds'],dict(labels=5,triples=9))
        self.assertFalse(anchor_report['finite_exclusion_kernel_checked'])
        self.assertEqual(len(anchor_report['replay']['excluded_cases']),16)
        self.assertTrue(all(not case['feasible'] for case in anchor_report['replay']['excluded_cases']))
        for component, proof in ((positive_nae,positive_nae_report),(anchor,anchor_report)):
            self.assertTrue(set(component['theorems']) <= proof['audited_declarations'].keys())
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        from np.research.exact_one_reverse.routes import STEPS as exact_one_steps, selected as exact_one_routes
        exact_one=components['exact-one-reverse-registered-routes']
        exact_one_compact=components['exact-one-short-terminal-emission']
        exact_one_receipt=json.loads((ROOT/exact_one['verification']).read_bytes())
        expected_exact_one=[r['id'] for r in exact_one_routes({'routes':routes})]
        self.assertEqual(exact_one['primitive_consumers'],list(exact_one_steps))
        self.assertEqual(exact_one['exact_route_consumers'],expected_exact_one)
        self.assertEqual(exact_one_receipt['routes'],expected_exact_one)
        self.assertEqual(len(expected_exact_one),28)
        self.assertEqual(len(set(expected_exact_one) & annotated.keys()),26)
        self.assertTrue(set(exact_one['theorems']+exact_one_compact['theorems']) <=
                        exact_one_receipt['audited_declarations'].keys())
        self.assertFalse(exact_one_compact['full_primitive_optimality'] or exact_one_compact['full_route_optimality'])
        exact_one_cases=exact_one_receipt['replay']['exhaustive']
        self.assertEqual(exact_one_cases['profiles'],1123)
        self.assertEqual(exact_one_cases['variable_savings']-exact_one_cases['triple_savings'],
                         exact_one_cases['shrinking'])
        self.assertEqual(exact_one_cases['positive_unit_counterexample'],[[5,4],[8,7]])
        self.assertEqual(exact_one_cases['positive_binary_savings'],[[11,7],[7,4]])
        binary_terminal=components['exact-one-binary-terminal-minimum']
        self.assertEqual(binary_terminal['lower_bounds'],dict(triples=1,helpers=1))
        self.assertFalse(binary_terminal['full_primitive_optimality'] or binary_terminal['full_route_optimality'])
        from np.research.exact_one_reverse.positive_routes import selected as positive_exact_one_routes
        positive=components['positive-exact-one-registered-routes']
        dense=components['positive-exact-one-dense-layout']
        minimum=components['positive-exact-one-complement-bank-minimum']
        expected_positive=[r['id'] for r in positive_exact_one_routes({'routes':routes})]
        self.assertEqual(positive['exact_route_consumers'],expected_positive)
        self.assertEqual(len(expected_positive),30)
        self.assertEqual(len(set(expected_positive) & annotated.keys()),28)
        self.assertEqual(minimum['lower_bounds'],dict(reference_wires=2,guard_triples='r+1'))
        self.assertEqual(minimum['lower_bounds'],minimum['upper_bounds'])
        for component in (positive,dense,minimum):
            proof=json.loads((ROOT/component['verification']).read_bytes())
            self.assertTrue(proof['successful'])
            self.assertTrue(set(component['theorems']) <= proof['audited_declarations'].keys())
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        dense_replay=json.loads((ROOT/dense['verification']).read_bytes())
        self.assertEqual(dense_replay['exhaustive']['profiles'],4452)
        self.assertEqual(dense_replay['exhaustive']['zero_counts'],2174)
        deletion_routes=components['registered-deletion-compiler-routes']
        arc_minimum=components['deletion-reciprocal-arc-minimum']
        deletion_proof=json.loads((ROOT/deletion_routes['verification']).read_bytes())
        self.assertTrue(deletion_proof['successful'])
        self.assertEqual(deletion_routes['exact_route_consumers'],deletion_proof['routes'])
        self.assertEqual(deletion_routes['uniform_count_route_consumers'],deletion_proof['counted_routes'])
        self.assertEqual(len(deletion_routes['primitive_consumers']),65)
        self.assertEqual(len(deletion_proof['routes']),135)
        self.assertEqual(len(set(deletion_proof['routes']) & annotated.keys()),125)
        self.assertEqual(len(set(deletion_proof['counted_routes']) & grid_uniform.keys()),8)
        self.assertEqual(deletion_routes['strict_factor'],2)
        self.assertEqual(arc_minimum['lower_bounds'],dict(arcs='2m'))
        self.assertEqual(arc_minimum['lower_bounds'],arc_minimum['upper_bounds'])
        for component in (deletion_routes,arc_minimum):
            self.assertTrue(set(component['theorems']) <= deletion_proof['audited_declarations'].keys())
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        from np.families.deletions import GraphDeletion
        from np.graphs import Graph
        from np.registry import build_reduction
        from np.research.graph_deletion.verify_registered_routes import expected as deletion_inventory
        from np.routing import build_route
        for route_id, steps in deletion_proof['counted_steps'].items():
            with self.subTest(route=route_id):
                domain=by_id[route_id][0]
                p=GraphDeletion(Graph(0,(),domain.startswith('directed-')),0,domain)
                exact=deletion_inventory(steps[0],build_reduction(steps[0],p),steps[:1])
                uniform=deletion_inventory(route_id,build_route(route_id,p),steps,True)
                self.assertTrue(exact['complete'] and uniform['complete'])
                self.assertEqual(len(exact['reverse']),1)
                self.assertEqual(len(uniform['reverse']),2)
        from np.research.set_matching.registered_routes import selected as matching_routes, STEPS as matching_steps
        matching=components['registered-matching-routes']
        matching_report=json.loads((ROOT/matching['verification']).read_bytes())
        self.assertTrue(matching_report['successful'])
        wanted_matching=[r['id'] for r in matching_routes(registry(),{'routes':routes})]
        wanted_uniform=[r['id'] for r in matching_routes(registry(),{'routes':routes},counted=True)]
        self.assertEqual(matching['primitive_consumers'],list(matching_steps))
        self.assertEqual(matching['exact_route_consumers'],wanted_matching)
        self.assertEqual(matching_report['routes'],wanted_matching)
        self.assertEqual(matching['uniform_count_route_consumers'],wanted_uniform)
        self.assertEqual(matching_report['counted_routes'],wanted_uniform)
        self.assertEqual((len(wanted_matching),len(wanted_uniform)),(59,4))
        self.assertEqual(len(set(wanted_matching) & annotated.keys()),55)
        self.assertTrue(set(wanted_uniform) <= grid_uniform.keys())
        binary_minimum=components['matching-private-binary-minimum']
        self.assertEqual(binary_minimum['lower_bounds'],dict(part_size=2,triples=4))
        for component in (matching,binary_minimum,components['matching-distinct-port-minimum'],
                          components['matching-identity-threshold-minimum']):
            self.assertTrue(set(component['theorems']) <= matching_report['audited_declarations'].keys())
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        from np.research.set_matching import registered_matching_ilp, verify_matching_ilp
        matching_ilp=components['matching-incidence-ilp-exact']
        extremes=components['matching-ilp-full-cube-and-rejection-minima']
        matching_ilp_report=current_focused_receipt(
            verify_matching_ilp.RECEIPT,matching_ilp['theorems']+extremes['theorems'])
        self.assertIsNotNone(matching_ilp_report)
        expected_ilp=[r['id'] for r in registered_matching_ilp.selected(registry(),{'routes':routes})]
        self.assertEqual(matching_ilp['exact_route_consumers'],expected_ilp)
        self.assertEqual(matching_ilp_report['routes'],expected_ilp)
        self.assertEqual((len(expected_ilp),len(set(expected_ilp)&annotated.keys())),(43,39))
        self.assertEqual(matching_ilp_report['replay']['direct']['profiles'],28)
        self.assertEqual(matching_ilp_report['replay']['direct']['completed_targets'],27)
        self.assertEqual(extremes['applicable_contracts'],['decision','exact','strict_division'])
        for component in (matching_ilp,extremes):
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        from np.research.clique_partitions import registered_routes as partition_routes, verify as partition_verify
        partition_maps=components['clique-partition-witness-maps']
        partition_minima=components['clique-partition-free-cube-minima']
        label_minima=components['clique-partition-binary-label-minimum']
        partition_report=current_focused_receipt(
            partition_verify.RECEIPT,partition_maps['theorems']+partition_minima['theorems']+label_minima['theorems'])
        self.assertIsNotNone(partition_report)
        expected=[r['id'] for r in partition_routes.selected(registry(),{'routes':routes})]
        self.assertEqual(partition_maps['exact_route_consumers'],expected)
        self.assertEqual(partition_report['routes'],expected)
        self.assertEqual((len(expected),len(set(expected)&annotated.keys())),(38,36))
        self.assertEqual(partition_maps['primitive_consumers'],[*partition_routes.STEPS,*partition_routes.COMPLEMENTS])
        self.assertEqual(partition_report['direct_variants'],partition_maps['primitive_consumers'])
        for section in ('direct','routes'):
            for kind in ('complete_yes','complete_no','lean_pairs'):
                self.assertGreater(partition_report['replay'][section][kind],0)
        self.assertEqual(partition_minima['applicable_contracts'],['decision','exact','strict_division'])
        bounds=partition_report['replay']['bounds']
        self.assertEqual((bounds['strict_profiles'],bounds['strict_words']),(7,254))
        self.assertEqual((bounds['binary_profiles'],bounds['binary_words']),(12,87))
        self.assertEqual(label_minima['primitive_consumers'],['CP04-sat-binary','CP04-3sat-binary'])
        for component in (partition_maps,partition_minima,label_minima):
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        from np.research.clique_partitions import partition_cnf_routes, verify_partition_cnf
        outgoing=components['clique-partition-binary-cnf-exact']
        cube_minima=components['clique-partition-cnf-cube-minima']
        outgoing_report=current_focused_receipt(
            verify_partition_cnf.RECEIPT,outgoing['theorems']+cube_minima['theorems'])
        self.assertIsNotNone(outgoing_report)
        expected_outgoing=[r['id'] for r in partition_cnf_routes.selected(registry(),{'routes':routes})]
        self.assertEqual(outgoing['exact_route_consumers'],expected_outgoing)
        self.assertEqual((len(expected_outgoing),len(set(expected_outgoing)&annotated.keys())),(46,43))
        self.assertEqual(outgoing_report['routes'],expected_outgoing)
        self.assertEqual(outgoing_report['direct_variants'],list(partition_cnf_routes.STEPS))
        expected_profiles=sum(len(partition_cnf_routes.route_fixtures(r)) for r in
                              partition_cnf_routes.selected(registry(),{'routes':routes}))
        self.assertEqual(outgoing_report['replay']['routes']['profiles'],expected_profiles)
        self.assertGreater(outgoing_report['replay']['direct']['lean_pairs'],0)
        self.assertGreater(outgoing_report['replay']['routes']['complete'],0)
        self.assertEqual(outgoing_report['replay']['strict_cube_profiles'],4)
        for component in (outgoing,cube_minima):
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        one_hot=components['clique-partition-one-hot-cnf-exact']
        one_hot_report=current_focused_receipt(one_hot['verification'],one_hot['theorems'])
        self.assertIsNotNone(one_hot_report)
        self.assertEqual(one_hot['primitive_consumers'],['CP04-sat-direct','CP04-sat-compact','CP04-3sat-compact'])
        self.assertEqual(one_hot_report['replay']['profiles'],57)
        self.assertEqual(one_hot_report['replay']['native_pairs'],417)
        self.assertTrue(one_hot['exact_parameters_verified'] and one_hot['semantic_verification'])
        comparison=components['clique-partition-two-block-layout-comparison']
        comparison_report=current_focused_receipt(comparison['verification'],comparison['theorems'])
        self.assertIsNotNone(comparison_report)
        self.assertEqual(comparison_report['replay']['profiles'],28)
        self.assertEqual(comparison['applicable_contracts'],['decision','exact'])
        self.assertFalse(comparison['full_primitive_optimality'] or comparison['full_route_optimality'])
        from np.research.clique_partitions import verify_numeric_frontier as numeric_frontier
        route_frontier=components['clique-partition-numeric-route-frontier']
        numeric_cube=components['clique-partition-numeric-cube-minima']
        route_report=current_focused_receipt(numeric_frontier.RECEIPT,
                                             route_frontier['theorems']+numeric_cube['theorems'])
        self.assertIsNotNone(route_report)
        self.assertEqual(route_report['registered_routes'],numeric_frontier.current_routes())
        self.assertEqual(route_report['replay']['routes_checked'],12*3*8)
        self.assertEqual(route_report['cube_profiles'],3)
        for field in ('independent_counts','complete_target_inventories','strict_raw_positive_profiles',
                      'raw_zero_profiles','live_width_detours','dominated_recipes'):
            self.assertGreater(route_report['replay'][field],0)
        self.assertEqual(len(route_frontier['exact_route_consumers']),3)
        self.assertEqual(numeric_cube['applicable_contracts'],['decision','exact','strict_division'])
        four=components['clique-partition-four-vertex-partition-payload']
        four_report=current_focused_receipt(four['verification'],four['theorems'])
        self.assertIsNotNone(four_report)
        self.assertEqual(four_report['replay']['sizes'],dict(normalized_exact=[7,2,14], raw_exact=[5,2,10],
                                                           raw_strict=[7,2,14], normalized_strict=[8,2,16]))
        self.assertEqual(four_report['replay']['pairs'],48)
        mixed_portfolio=components['clique-partition-mixed-route-frontier']
        portfolio_report=current_focused_receipt(mixed_portfolio['verification'],mixed_portfolio['theorems'])
        self.assertIsNotNone(portfolio_report)
        self.assertEqual(portfolio_report['replay']['tapes'],13*3*16)
        self.assertEqual(portfolio_report['tradeoff']['direct/mixed'],[66,91,6006])
        self.assertGreater(portfolio_report['replay']['strict_positive'],0)
        scoped={cell['target']: cell['lean_scoped_route_components'] for cell in atlas['cells']
                if cell['source']==numeric_frontier.plans.SOURCE and cell['target'] in numeric_frontier.plans.TAILS}
        self.assertEqual(scoped,{
            endpoint: [route_frontier['id'],numeric_cube['id'] if endpoint!='partition' else four['id'],
                       mixed_portfolio['id'],'sat-mixed-radix-suffix']
            for endpoint in numeric_frontier.plans.TAILS
        })
        deletion_scopes={(cell['source'],cell['target']) for cell in atlas['cells']
                         if 'deletion-signed-numeric-frontier' in cell.get('lean_scoped_route_components',[])}
        self.assertEqual(deletion_scopes,{
            (source,endpoint)
            for source in ('feedback-vertex-set','odd-cycle-transversal','directed-feedback-arc-set',
                           'directed-feedback-vertex-set')
            for endpoint in numeric_frontier.plans.TAILS
        })
        deletion_portfolio=components['deletion-signed-mixed-numeric-portfolio']
        deletion_report=current_focused_receipt(deletion_portfolio['verification'],deletion_portfolio['theorems'])
        self.assertIsNotNone(deletion_report)
        self.assertEqual(deletion_report['replay']['tapes'],9*3*96)
        self.assertGreater(deletion_report['replay']['lean_raw_pairs'],0)
        self.assertEqual(deletion_scopes,{(cell['source'],cell['target']) for cell in atlas['cells']
                         if deletion_portfolio['id'] in cell.get('lean_scoped_route_components',[])})
        from np.research.mixed_radix import verify_lean as mixed_radix
        mixed=components['sat-mixed-radix-suffix']
        mixed_report=current_focused_receipt(mixed['verification'],mixed['theorems'])
        self.assertIsNotNone(mixed_report)
        consumers=mixed_radix.checked_consumers()
        self.assertEqual(mixed_report['registered_consumers'],consumers)
        self.assertEqual(mixed['registered_suffix_consumers'],[row['id'] for row in consumers])
        self.assertEqual(len(consumers),141)
        self.assertEqual(mixed_report['replay']['composed_prefix_profiles'],32)
        self.assertGreater(mixed_report['replay']['strict_positive'],0)
        mixed_cells={(cell['source'],cell['target']) for cell in atlas['cells']
                     if mixed['id'] in cell.get('lean_scoped_route_components',[])}
        self.assertEqual(mixed_cells,{(r['source'],r['target']) for r in consumers} |
                         {('sat','subset-sum'),('3sat','subset-sum')})
        walk_portfolio=components['long-walk-narrow-prefix-frontier']
        walk_report=current_focused_receipt(walk_portfolio['verification'],walk_portfolio['theorems'])
        self.assertIsNotNone(walk_report)
        self.assertEqual(walk_report['replay']['target_inventories'],144)
        self.assertGreater(walk_report['replay']['guarded_ties'],0)
        self.assertGreater(walk_report['replay']['strict_dominance'],0)
        walk_cells={(cell['source'],cell['target']) for cell in atlas['cells']
                    if walk_portfolio['id'] in cell.get('lean_scoped_route_components',[])}
        self.assertEqual(walk_cells,{('longest-path','3sat'),('longest-cycle','3sat')})
        rank_components=('complete-walk-ranked-cnf','complete-walk-ranked-knapsack')
        rank_cells={(cell['source'],cell['target']) for cell in atlas['cells']
                    if set(rank_components) & set(cell.get('lean_scoped_route_components',()))}
        self.assertEqual(rank_cells,{(s,t) for s in ('longest-path','longest-cycle')
                                     for t in ('sat','3sat','knapsack')})
        for key in rank_components:
            c=components[key]
            receipt=current_focused_receipt(c['verification'],c['theorems'])
            self.assertIsNotNone(receipt)
            self.assertEqual(receipt['replay']['threshold_profiles'],127)
            self.assertEqual(receipt['replay']['competing_weight_tapes'],767)
            self.assertFalse(c['full_primitive_optimality'] or c['full_route_optimality'])
        factor=components['complete-walk-knapsack-factor-minimum']
        counted=current_focused_receipt(factor['verification'],factor['theorems'])
        self.assertIsNotNone(counted)
        self.assertEqual(counted['payload_by_factor']['13'],35)
        self.assertEqual(counted['tagged_count'],factor['strict_factor']*counted['exact_count'])
        self.assertEqual({(cell['source'],cell['target']) for cell in atlas['cells']
                          if factor['id'] in cell.get('lean_scoped_route_components',())},
                         {('longest-path','knapsack'),('longest-cycle','knapsack')})
        self.assertFalse(factor['full_primitive_optimality'] or factor['full_route_optimality'])
        payload=components['complete-walk-knapsack-payload-minima']
        packed=current_focused_receipt(payload['verification'],payload['theorems'])
        self.assertIsNotNone(packed)
        self.assertEqual(packed['one_bit_targets'],4060)
        self.assertEqual(packed['complete_counted_target_inventories'],8)
        self.assertEqual((packed['true_decision_payload_bits'],packed['exact_payload_bits'],
                          packed['strict_payload_bits']),(2,27,29))
        self.assertEqual({(cell['source'],cell['target']) for cell in atlas['cells']
                          if payload['id'] in cell.get('lean_scoped_route_components',())},
                         {('longest-path','knapsack'),('longest-cycle','knapsack')})
        self.assertFalse(payload['full_primitive_optimality'] or payload['full_route_optimality'])
        fifteen=components['ranked-fifteen-cnf-frontier']
        binary=current_focused_receipt(fifteen['verification'],fifteen['theorems'])
        self.assertIsNotNone(binary)
        self.assertEqual(binary['pair_spectrum']['pairs'],27261)
        self.assertEqual(binary['replay']['source_inventories'],24)
        fifteen_cells={(cell['source'],cell['target']) for cell in atlas['cells']
                       if fifteen['id'] in cell.get('lean_scoped_route_components',())}
        self.assertEqual(fifteen_cells,{(s,t) for s in ('longest-path','longest-cycle',
                         'undirected-hamiltonian-path','undirected-hamiltonian-cycle','tsp')
                         for t in ('sat','3sat')})
        self.assertFalse(fifteen['full_primitive_optimality'] or fifteen['full_route_optimality'])
        from np.research.ranked_choices.verify_fifteen import CHOICE_IDS, WALK_IDS

        choice_expected = {
            'ranked-choice-fifteen-cnf': {(s,t) for s in CHOICE_IDS for t in ('sat','3sat')},
            'ranked-choice-fifteen-ilp': {(s,'binary-ilp') for s in (*CHOICE_IDS,*WALK_IDS)},
        }
        choice_cells = set()
        for key, expected in choice_expected.items():
            component = components[key]
            verified = current_focused_receipt(component['verification'],component['theorems'])
            self.assertIsNotNone(verified)
            self.assertEqual(verified['replay']['target_inventories'],84)
            self.assertEqual(verified['replay']['large_tapes'],36)
            covered = {(c['source'],c['target']) for c in atlas['cells']
                       if key in c.get('lean_scoped_route_components',())}
            self.assertEqual(covered, expected)
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
            choice_cells.update(covered)
        coloring = components['ranked-choice-fifteen-coloring']
        self.assertIsNotNone(current_focused_receipt(coloring['verification'],coloring['theorems']))
        self.assertFalse(coloring['full_primitive_optimality'] or coloring['full_route_optimality'])
        color_cells = {(c['source'],c['target']) for c in atlas['cells']
                       if coloring['id'] in c.get('lean_scoped_route_components',())}
        self.assertEqual(color_cells, {(s,'3-coloring') for s in (*CHOICE_IDS,*WALK_IDS)})
        subsets = components['ranked-choice-fifteen-subsets']
        self.assertIsNotNone(current_focused_receipt(subsets['verification'],subsets['theorems']))
        self.assertFalse(subsets['full_primitive_optimality'] or subsets['full_route_optimality'])
        subset_targets = {(c['source'],c['target']) for c in atlas['cells']
                          if subsets['id'] in c.get('lean_scoped_route_components',())}
        self.assertEqual(subset_targets, {(s,t) for s in (*CHOICE_IDS,*WALK_IDS)
                                           for t in ('independent-set','vertex-cover','clique')})
        edge_frontier = components['ranked-choice-fifteen-subset-edge-frontier']
        edge_replay = current_focused_receipt(edge_frontier['verification'],edge_frontier['theorems'])
        self.assertIsNotNone(edge_replay)
        self.assertEqual(edge_replay['replay']['labeled_graphs_through_six'],33868)
        self.assertGreater(edge_replay['replay']['lean_pairs'],0)
        self.assertEqual(edge_frontier['applicable_contracts'], ['exact','strict_division'])
        self.assertFalse(edge_frontier['full_primitive_optimality'] or edge_frontier['full_route_optimality'])
        edge_targets = {(c['source'],c['target']) for c in atlas['cells']
                        if edge_frontier['id'] in c.get('lean_scoped_route_components',())}
        self.assertEqual(edge_targets, {(s,t) for s in (*CHOICE_IDS,*WALK_IDS)
                                         for t in ('independent-set','vertex-cover')})
        clique_frontier = components['ranked-choice-fifteen-clique-edge-frontier']
        self.assertIsNotNone(current_focused_receipt(clique_frontier['verification'],clique_frontier['theorems']))
        self.assertEqual(clique_frontier['applicable_contracts'],['exact','strict_division'])
        self.assertFalse(clique_frontier['full_primitive_optimality'] or clique_frontier['full_route_optimality'])
        self.assertEqual({(c['source'],c['target']) for c in atlas['cells']
                          if clique_frontier['id'] in c.get('lean_scoped_route_components',())},
                         {(s,'clique') for s in (*CHOICE_IDS,*WALK_IDS)})
        required = components['maxsat-required-clause-frontier']
        audit = current_focused_receipt(required['verification'], required['theorems'])
        self.assertIsNotNone(audit)
        roster = audit['registered_consumers']
        self.assertEqual(required['registered_suffix_consumers'], [r['id'] for r in roster])
        self.assertEqual(sum(bool(r['prefix']) for r in roster), 94)
        self.assertEqual(audit['replay']['prefix_inventories'], 98 * 2 * 2)
        self.assertEqual(audit['replay']['two_variable_tapes'], 512)
        self.assertGreater(audit['replay']['outside_semantic_minimum'], 0)
        self.assertFalse(required['full_route_optimality'] or required['full_primitive_optimality'])
        required_cells = {(c['source'],c['target']) for c in atlas['cells']
                          if required['id'] in c.get('lean_scoped_route_components', ())}
        self.assertEqual(required_cells, {(s,t) for s in atlas['selected_problems']
                                          for t in ('maxsat','weighted-partial-maxsat') if s != t})
        from np.research.hamiltonian_ports import verify_terminal
        from np.research.hamiltonian_ports import verify_optional_fibers as optional
        optional_report = current_focused_receipt(optional.RECEIPT, optional.DECLARATIONS)
        self.assertIsNotNone(optional_report)
        proof = components['sat-hamiltonian-optional-fibers']
        self.assertFalse(proof['full_primitive_optimality'] or proof['full_route_optimality'])
        self.assertEqual(set(proof['primitive_consumers']),
                         {'H03D-sat', 'H03D-3sat', 'H06D-sat', 'H06D-3sat'})
        cube = optional_report['signed_cube']
        self.assertEqual((cube['inventories'], cube['cycles'], cube['nonuniform']), (512, 13824, 384))
        for field in ('strict_positive', 'exact_positive', 'lean_tags', 'lean_assignments',
                      'nonuniform', 'suffix_round_trips', 'block_words'):
            self.assertGreater(optional_report['replay'][field], 0)
        terminals = current_focused_receipt(verify_terminal.RECEIPT, verify_terminal.DECLARATIONS)
        self.assertIsNotNone(terminals)
        self.assertEqual(len(terminals['registered_consumers']), 413)
        self.assertEqual(terminals['replay']['prefix_profiles'], 413 * 2 * 3)
        self.assertEqual(terminals['replay']['ternary_profiles'], 256 * 3)
        for field in ('strict_savings', 'decision_excess', 'strict_positive', 'lean_pairs',
                      'complete_yes', 'complete_no', 'measured_endpoints'):
            self.assertGreater(terminals['replay'][field], 0)
        terminal_cells = set()
        for key, target_set, expected in (
                ('terminal-hamiltonian-ports', set(verify_terminal.ENDS), 363),
                ('terminal-exact-one-clauses', {verify_terminal.ONE}, 48)):
            part = components[key]
            self.assertFalse(part['full_primitive_optimality'] or part['full_route_optimality'])
            self.assertEqual(part['applicable_contracts'], ['decision','exact','strict_division'])
            rows = [r for r in terminals['registered_consumers'] if r['target'] in target_set]
            self.assertEqual(part['registered_suffix_consumers'], [r['id'] for r in rows])
            actual = {(c['source'],c['target']) for c in atlas['cells']
                      if key in c.get('lean_scoped_route_components', ())}
            self.assertEqual(len(actual), expected)
            self.assertEqual(actual, {(r['source'],r['target']) for r in rows})
            terminal_cells.update(actual)
        width_cells = {(p['source'], p['target']) for p in components['witness-width-exact']['scoped_route_cells']}
        self.assertEqual(atlas['witness_width_optimality_cells'], len(width_cells))
        suffixes = set()
        for key, expected in (('paired-literal-coverage', 83), ('private-domination-frontier', 49),
                              ('deletion-singleton-choices', 192), ('compact-exact-one-matching', 148),
                              ('positive-exact-one-polarity-bank', 49), ('layered-graph-maps', 147),
                              ('shifted-pinned-color-path', 96), ('shifted-labelled-color-path', 97),
                              ('first-true-subset-choices', 172), ('signed-clause-tables', 86),
                              ('semijoin-table-support', 100), ('three-port-exact-cover', 47),
                              ('rank-steiner-penalty', 49), ('signed-nae-fibers', 48),
                              ('direct-positive-nae-aliases', 1), ('counted-positive-nae-aliases', 48)):
            part = components[key]
            actual = {(c['source'], c['target']) for c in atlas['cells']
                      if key in c.get('lean_scoped_route_components', ())}
            self.assertEqual(len(actual), expected)
            if key == 'rank-steiner-penalty':
                self.assertEqual(actual, {(s, 'steiner-tree') for s in atlas['selected_problems']
                                          if s != 'steiner-tree'})
                self.assertEqual(part['strict_factor'], 2)
            if key == 'three-port-exact-cover':
                excluded = {'exact-cover', 'x3c', 'perfect-3-dimensional-matching'}
                self.assertEqual(actual, {(s, 'exact-cover') for s in atlas['selected_problems']
                                          if s not in excluded})
            if key == 'semijoin-table-support':
                self.assertEqual(len(part['registered_suffix_consumers']), 98)
                self.assertEqual(set(part['identity_inputs']), {'binary-csp', 'finite-csp'})
                self.assertEqual(actual, {(s, t) for s in atlas['selected_problems']
                                          for t in ('finite-csp', 'binary-csp')})
            if key == 'direct-positive-nae-aliases':
                self.assertEqual(actual, {('nae-3sat', 'positive-nae-3sat')})
                self.assertEqual(part['strict_factor'], 2)
            if key == 'shifted-labelled-color-path':
                self.assertEqual(part['applicable_contracts'], ['decision', 'strict_division'])
                self.assertEqual(part['strict_factor'], 6)
            elif key == 'counted-positive-nae-aliases':
                self.assertEqual(part['applicable_contracts'], ['decision', 'strict_division'])
                self.assertEqual(part['strict_factor'], 2)
                self.assertEqual(actual, {(s, 'positive-nae-3sat') for s in atlas['selected_problems']
                                          if s not in {'nae-3sat', 'positive-nae-3sat'}})
            elif key == 'signed-nae-fibers':
                self.assertEqual(part['applicable_contracts'], ['decision', 'strict_division'])
                self.assertEqual(part['strict_factor'], 2)
                self.assertEqual(actual, {(s, 'nae-3sat') for s in atlas['selected_problems']
                                          if s not in {'nae-3sat', 'positive-nae-3sat'}})
            else:
                self.assertEqual(part['applicable_contracts'], ['decision', 'exact', 'strict_division'])
            self.assertFalse(part['full_route_optimality'] or part['full_primitive_optimality'])
            suffixes.update(actual)
        previous = (suffixes | width_cells | terminal_cells | required_cells | mixed_cells |
                    deletion_scopes | walk_cells | rank_cells | fifteen_cells | choice_cells |
                    color_cells | subset_targets | {(numeric_frontier.plans.SOURCE,q) for q in scoped})
        ids = atlas['selected_problems']
        diagonal = {(s,s) for s in ids}
        portfolios = {(c['source'],c['target']) for c in components['exact-route-portfolio']['scoped_route_cells']}
        self.assertEqual(len(previous),2065)
        self.assertEqual(len(diagonal & previous),5)
        self.assertEqual(len(portfolios),390)
        self.assertFalse(portfolios & (previous | diagonal))
        self.assertEqual(previous | diagonal | portfolios,{(s,t) for s in ids for t in ids})
        self.assertEqual(atlas['scoped_route_optimality_cells'],len(previous | diagonal | portfolios))
        self.assertFalse(mixed['full_primitive_optimality'] or mixed['full_route_optimality'])
        for component in (route_frontier,numeric_cube,four,mixed_portfolio,deletion_portfolio):
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        label_width=components['normalized-coloring-label-width']
        label_width_report=current_focused_receipt(label_width['verification'],label_width['theorems'])
        self.assertIsNotNone(label_width_report)
        self.assertEqual(len(label_width['primitive_consumers']),4)
        self.assertEqual(label_width_report['replay']['profiles'],104)
        self.assertEqual(label_width['lower_bounds'],label_width['upper_bounds'])
        self.assertFalse(label_width.get('semantic_verification') or label_width['full_primitive_optimality'])
        normalized=components['normalized-coloring-cnf-exact']
        normalized_report=current_focused_receipt(normalized['verification'],normalized['theorems'])
        self.assertIsNotNone(normalized_report)
        self.assertEqual(normalized['primitive_consumers'],label_width['primitive_consumers'])
        self.assertEqual(normalized_report['replay'],dict(profiles=106,clauses=10656,pairs=802,positive=92,negative=14))
        self.assertTrue(normalized['semantic_verification'])
        self.assertFalse(normalized['full_primitive_optimality'] or normalized['full_route_optimality'])
        from np.research.color_tables import raw_coloring_routes, verify_raw_coloring
        raw=components['raw-coloring-cnf-exact']
        minima=components['raw-coloring-edgeless-variable-minima']
        raw_report=current_focused_receipt(verify_raw_coloring.RECEIPT,raw['theorems']+minima['theorems'])
        self.assertIsNotNone(raw_report)
        expected_raw=[r['id'] for r in raw_coloring_routes.selected(registry(),{'routes':routes})]
        self.assertEqual(raw['exact_route_consumers'],expected_raw)
        self.assertEqual((len(expected_raw),len(set(expected_raw)&annotated.keys())),(96,88))
        self.assertEqual(raw_report['routes'],expected_raw)
        self.assertEqual(raw_report['direct_variants'],list(raw_coloring_routes.STEPS))
        self.assertEqual(raw_report['replay']['rank']['strict_profiles'],12)
        self.assertEqual(raw_report['replay']['routes']['profiles'],272)
        self.assertGreater(raw_report['replay']['rank']['smaller_than_registered'],0)
        self.assertGreater(raw_report['replay']['direct']['size_only'],0)
        for component in (raw,minima):
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        from np.research.native_hamiltonian_paths import path_verifier_routes, verify_path_verifier
        paths=components['hamiltonian-path-verifier-exact']
        comparisons=components['hamiltonian-path-verifier-comparisons']
        path_report=current_focused_receipt(verify_path_verifier.RECEIPT,paths['theorems']+comparisons['theorems'])
        self.assertIsNotNone(path_report)
        path_routes=[r['id'] for r in path_verifier_routes.selected(registry(),{'routes':routes})]
        self.assertEqual((len(path_routes),len(set(path_routes)&annotated.keys())),(126,114))
        self.assertEqual(paths['exact_route_consumers'],path_routes)
        self.assertEqual(path_report['routes'],path_routes)
        self.assertEqual(path_report['direct_variants'],list(path_verifier_routes.STEPS))
        self.assertEqual(path_report['replay']['direct']['profiles'],256)
        self.assertEqual(path_report['replay']['direct']['smaller'],202)
        self.assertEqual(path_report['replay']['division']['strict_positive'],12)
        self.assertGreater(path_report['replay']['routes']['complete'],0)
        for component in (paths,comparisons):
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        from np.research.long_walks import verify_walk_live, verify_walk_rejections
        live=components['long-walk-cnf-live']
        frontier=components['long-walk-cnf-row-frontier']
        walk_report=current_focused_receipt(verify_walk_live.RECEIPT,live['theorems']+frontier['theorems'])
        self.assertIsNotNone(walk_report)
        self.assertEqual(walk_report['direct_variants'],[r['id'] for r in verify_walk_live.entries(registry())])
        self.assertEqual(walk_report['replay']['live']['profiles'],939)
        self.assertEqual(walk_report['replay']['live']['complete'],279)
        self.assertEqual(walk_report['replay']['edgeless']['complete'],39)
        walk_guards=current_focused_receipt(verify_walk_rejections.RECEIPT,verify_walk_rejections.DECLARATIONS)
        self.assertIsNotNone(walk_guards)
        self.assertEqual(walk_guards['replay'],dict(order=167,component=100,forest=81,primitive_profiles=1044))
        for component in (live,frontier):
            self.assertFalse(component.get('exact_route_consumers'))
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        from np.research.long_walks import registered_walk_routes, verify_registered_walk_routes
        walk_routes=components['long-walk-cnf-registered']
        walk_minima=components['long-walk-edgeless-cube-minima']
        walk_dispatch=current_focused_receipt(verify_registered_walk_routes.RECEIPT,
                                              walk_routes['theorems']+walk_minima['theorems'])
        wanted_walk=[r['id'] for r in registered_walk_routes.selected(registry(),{'routes':routes})]
        self.assertIsNotNone(walk_dispatch)
        self.assertEqual((len(wanted_walk),len(set(wanted_walk)&annotated.keys())),(94,86))
        self.assertEqual(walk_routes['exact_route_consumers'],wanted_walk)
        self.assertEqual(walk_dispatch['routes'],wanted_walk)
        self.assertEqual(walk_dispatch['replay']['partitions'],76)
        self.assertEqual(walk_dispatch['replay']['direct']['profiles'],1368)
        self.assertEqual(walk_dispatch['replay']['tagged'],dict(profiles=7,pairs=254))
        for branch in ('order','singleton','component','forest','rank','live'):
            self.assertGreater(walk_dispatch['replay']['direct'][branch],0)
        from np.research.graph_deletion import verify_cover_to_directed
        gd01=components['cover-to-directed-deletion']
        gd01_report=current_focused_receipt(verify_cover_to_directed.RECEIPT,gd01['theorems'])
        wanted_gd01=[r['id'] for r in verify_cover_to_directed.selected({'routes':routes})]
        self.assertIsNotNone(gd01_report)
        self.assertEqual(len(wanted_gd01),3)
        self.assertEqual(gd01['exact_route_consumers'],wanted_gd01)
        self.assertEqual(gd01_report['routes'],wanted_gd01)
        self.assertGreater(gd01_report['replay']['routes']['positive'],0)
        for component in (walk_routes,walk_minima,gd01):
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        from np.families.boolean import TripleFormula
        from np.families.set_matching import matching_oracle
        free=build_reduction('SM10-1-in-3sat',TripleFormula(1,(),'1-in-3sat'))
        self.assertEqual(free.target.triples,((0,0,0),(1,1,1),(0,1,1),(1,0,0)))
        self.assertEqual(set(matching_oracle(free.target)),{free.encode((False,)),free.encode((True,))})
        from np.research.set_matching.registered_sm10 import STEPS as sm10_steps, selected as sm10_routes
        sm10=components['exact-one-matching-witnesses']
        sm10_report=json.loads((ROOT/sm10['verification']).read_bytes())
        wanted_sm10=[r['id'] for r in sm10_routes(registry(),{'routes':routes})]
        self.assertTrue(sm10_report['successful'])
        self.assertEqual(sm10['primitive_consumers'],list(sm10_steps))
        self.assertEqual(sm10['exact_route_consumers'],wanted_sm10)
        self.assertEqual(sm10_report['routes'],wanted_sm10)
        self.assertEqual(len(wanted_sm10),111)
        self.assertEqual(len(set(wanted_sm10) & annotated.keys()),105)
        self.assertEqual(sm10_report['replay']['direct']['profiles'],89)
        self.assertEqual(sm10_report['replay']['independent_targets']['profiles'],63)
        self.assertTrue(set(sm10['theorems']) <= sm10_report['audited_declarations'].keys())
        self.assertFalse(sm10['full_primitive_optimality'] or sm10['full_route_optimality'])
        from np.research.circuits import registered_sat_circuit, registered_circuit_cnf
        circuit_audits = (
            (registered_sat_circuit,'sat-circuit-witnesses','sat-circuit-inversion-minimum',36,34,190),
            (registered_circuit_cnf,'circuit-cnf-witnesses','circuit-cnf-reachable-gate-minimum',31,29,60),
        )
        for recipe, exact_id, bound_id, total, ranked, direct in circuit_audits:
            exact = components[exact_id]
            bound = components[bound_id]
            circuit_receipt = json.loads((ROOT/exact['verification']).read_bytes())
            expected = [r['id'] for r in recipe.selected(registry(),{'routes':routes})]
            self.assertTrue(circuit_receipt['successful'])
            self.assertEqual(exact['primitive_consumers'],list(recipe.STEPS))
            self.assertEqual(exact['exact_route_consumers'],expected)
            self.assertEqual(circuit_receipt['routes'],expected)
            self.assertEqual((len(expected),len(set(expected) & annotated.keys())),(total,ranked))
            self.assertEqual(circuit_receipt['replay']['direct']['profiles'],direct)
            for component in (exact,bound):
                self.assertTrue(set(component['theorems']) <= circuit_receipt['audited_declarations'].keys())
                self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
        circuit = components['circuit-cnf-witnesses']
        counted_circuit = [r['id'] for r in registered_circuit_cnf.selected(registry(),{'routes':routes},counted=True)]
        self.assertEqual(circuit['uniform_count_route_consumers'],counted_circuit)
        self.assertEqual(circuit['strict_factor'],2)
        self.assertEqual(len(counted_circuit),2)
        self.assertTrue(set(counted_circuit) <= grid_uniform.keys())
        circuit_receipt = json.loads((ROOT/circuit['verification']).read_bytes())
        self.assertEqual(circuit_receipt['counted_routes'],counted_circuit)
        self.assertGreater(circuit_receipt['replay']['factor_two']['forward_pairs'],0)
        for component_id in ('circuit-and-layout-frontier','circuit-helper-free-or-minimum'):
            bound = components[component_id]
            gate_receipt = json.loads((ROOT/bound['verification']).read_bytes())
            self.assertTrue(gate_receipt['successful'])
            self.assertEqual(gate_receipt['target_inventories'],32)
            self.assertTrue(set(bound['theorems']) <= gate_receipt['audited_declarations'].keys())
            self.assertFalse(bound['full_primitive_optimality'] or bound['full_route_optimality'])
        domination=components['domination-registered-exact-routes']
        domination_receipt=json.loads((ROOT/domination['verification']).read_text(encoding='utf-8'))
        self.assertEqual(set(domination['primitive_consumers']),
                         {'K25-dom-sat','K25-dom-3sat','K25-dom-cover'})
        self.assertEqual(domination['exact_route_consumers'],domination_receipt['routes'])
        self.assertEqual(len(domination['exact_route_consumers']),63)
        self.assertTrue(set(domination_receipt['routes']) <= annotated.keys())
        self.assertTrue(set(domination['theorems']) <= domination_receipt['audited_declarations'].keys())
        self.assertIn('domination-private-block-minimum',primitives['K25-dom-sat']['lean_scoped_components'])
        self.assertIn('domination-positive-coverage-minimum',primitives['K25-dom-cover']['lean_scoped_components'])
        self.assertFalse(components['domination-private-block-minimum']['full_primitive_optimality'])
        fixed_path=next(c for c in evidence['components'] if c['id']=='fixed-hamiltonian-path-cycle')
        self.assertEqual(set(fixed_path['exact_route_consumers']),
                         {route['id'] for route in routes if 'K25-st-dhc' in route['steps']})
        self.assertIn(fixed_path['id'],primitives['K25-st-dhc']['lean_scoped_components'])
        self.assertFalse(fixed_path['full_primitive_optimality'] or fixed_path['full_route_optimality'])
        native_paths=next(c for c in evidence['components'] if c['id']=='native-hamiltonian-paths')
        self.assertIn(native_paths['id'],primitives['LW01-longest-path']['lean_scoped_components'])
        for identifier in ('RB01-dhp','RB01-uhp'):
            self.assertIn(native_paths['id'],primitives[identifier]['lean_scoped_components'])
        self.assertEqual(len(native_paths['exact_route_consumers']),6)
        self.assertEqual(native_paths['verified_branches']['empty_undirected_path'],[1,0,1])
        self.assertIn('exact-cover-private-agreement',primitives['X01']['lean_scoped_components'])
        self.assertIn('exact-cover-separated-ilp-columns',primitives['X03']['lean_scoped_components'])
        self.assertIn('exact-cover-one-hot-cnf-columns',primitives['X02-sat']['lean_scoped_components'])
        for identifier in ('RB01-dhp','RB01-uhp'):
            self.assertIn('hamiltonian-path-detected-attachments',primitives[identifier]['lean_scoped_components'])
            self.assertNotIn('hamiltonian-path-fixed-attachments',primitives[identifier]['lean_scoped_components'])
        self.assertIn('sat-three-decision-prefix',primitives['R02D']['lean_scoped_components'])
        payload=next(c for c in evidence['components'] if c['id']=='free-three-partition-payload-minima')
        self.assertEqual(payload['lower_bounds'],payload['upper_bounds'])
        self.assertEqual(payload['lower_bounds'],
            dict(decision=0,normalized_exact=14,normalized_positive_uniform=14,
                 normalized_strict_uniform=16,raw_exact=10,raw_positive_uniform=10,
                 raw_strict_uniform=14))
        positional=next(c for c in evidence['components'] if c['id']=='sat-subset-sum-positional')
        self.assertEqual(positional['primitive_consumers'],['K25-sum-sat','K25-sum-3sat'])
        self.assertTrue(positional['semantic_verification'] and positional['exact_parameters_verified'])
        production=next(c for c in evidence['components'] if c['id']=='production-positive-partition-policy')
        self.assertEqual(production['primitive_consumers'],['K25-sum-partition'])
        self.assertEqual(production['upper_bounds']['three_free'],[7,2,14])
        self.assertFalse(production['full_primitive_optimality'] or production['full_route_optimality'])
        self.assertTrue({'NPFormal.PartitionPolicy.reduction','NPFormal.PartitionPolicy.rawReduction',
            'NPFormal.PartitionVectors.parameters','NPFormal.PartitionVectors.payload'}<=set(report['audited_declarations']))
        frontier=next(c for c in evidence['components'] if c['id']=='free-three-positive-sum-field-frontier')
        self.assertEqual(frontier['applicable_contracts'],['exact','positive_uniform'])
        self.assertEqual(frontier['upper_bounds']['exact_positive_uniform_pareto'],[[5,2,2,12],[8,1,1,9]])
        self.assertIn('Decision-only true-instance elimination',frontier['scope'])
        forward=next(c for c in evidence['components'] if c['id']=='total-forward-partition-portfolio')
        self.assertEqual(forward['primitive_consumers'],[])
        self.assertFalse(forward['full_primitive_optimality'] or forward['full_route_optimality'])
        self.assertTrue(forward['relative_reference_dominance'])
        numeric=next(c for c in evidence['components'] if c['id']=='numeric-linear-pair-ordinary-witnesses')
        numeric_ids={e['id'] for e in registry()['implementations'] if e['function'] in ('numeric_to_ilp','sum_to_knapsack')}
        self.assertEqual(set(numeric['primitive_consumers']),numeric_ids)
        self.assertEqual(numeric['evidence'],'kernel_checked_component')
        self.assertFalse(numeric['full_primitive_optimality'] or numeric['full_route_optimality'])
        row_min=next(c for c in evidence['components'] if c['id']=='all-helper-projected-ilp-row-minimum')
        self.assertTrue(row_min['strict_division_helper_minimum_proved'])
        self.assertEqual(row_min['lower_bounds']['rows_positive_uniform'],2)
        self.assertIn('Nonprojective codecs',row_min['scope'])
        field_frontier=next(c for c in evidence['components'] if c['id']=='projected-ilp-complete-field-pareto')
        self.assertEqual(field_frontier['upper_bounds']['decision_exact_pareto'],
                         [[2,2,4,2,2,12],[3,2,5,2,1,14]])
        self.assertEqual(field_frontier['upper_bounds']['strict_pareto'],
                         [[3,2,4,2,2,16],[4,2,5,2,1,18]])
        self.assertEqual(field_frontier['lower_bounds']['strict_unit_rhs_private_variables'],2)
        self.assertIn('separately prescribed q>2',field_frontier['scope'])
        free_bit=next(c for c in evidence['components'] if c['id']=='generic-ilp-free-bit-count-transport')
        self.assertEqual(free_bit['applicable_contracts'],['positive_uniform'])
        self.assertFalse(free_bit['strict_division_helper_minimum_proved'])
        seeded=next(c for c in evidence['components'] if c['id']=='seeded-weighted-word-reference-savings')
        self.assertEqual(seeded['primitive_consumers'],[])
        self.assertTrue(seeded['relative_reference_dominance'])
        self.assertEqual(seeded['lower_bounds'],{})
        self.assertFalse(seeded['full_primitive_optimality'])
        for name in ('guarded-functional-programs','joint-word-compiler-semantics',
                     'unsigned-constant-comparator-semantics','modular-sum-comparator-and-cached-evaluation'):
            backend=next(c for c in evidence['components'] if c['id']==name)
            self.assertTrue(backend['semantic_verification'])
            self.assertEqual(backend['lower_bounds'],{})
            self.assertFalse(backend['strict_division_helper_minimum_proved'])
            self.assertEqual(backend['primitive_consumers'],[])
        all_ilp_cnf={e['id'] for e in registry()['implementations'] if e['function']=='ilp_to_cnf'}
        for name in ('weighted-word-integer-accumulation','complete-mixed-ilp-ordinary-witnesses',
                     'mixed-ilp-complete-parameter-vector','actual-clausal-frontend-reference-dominance'):
            component=next(c for c in evidence['components'] if c['id']==name)
            self.assertEqual(component['evidence'],'kernel_checked_component')
            self.assertEqual(set(component['primitive_consumers']),all_ilp_cnf)
            self.assertFalse(component['full_primitive_optimality'] or component['full_route_optimality'])
            self.assertFalse(component['strict_division_helper_minimum_proved'])
        dominance=next(c for c in evidence['components'] if c['id']=='actual-clausal-frontend-reference-dominance')
        self.assertTrue(dominance['relative_reference_dominance'])
        self.assertIn('Raw long clauses can have larger maximum width',dominance['scope'])
        projected=next(c for c in evidence['components'] if c['id']=='projected-cell-width-minimum')
        self.assertTrue(projected['unrestricted_helper_count_width_minimum'])
        self.assertEqual(projected['lower_bounds'],{'maximum_clause_width':3})
        self.assertEqual(projected['lower_bounds'],projected['upper_bounds'])
        self.assertEqual(projected['attained_factors'],[1,2])
        self.assertEqual(projected['primitive_consumers'],[])
        self.assertIn('no helper-count bound',projected['scope'])
        self.assertIn('nonlocal codec optima',projected['scope'])
        fibers=next(c for c in evidence['components'] if c['id']=='ordinary-boundary-fiber-transport')
        self.assertFalse(fibers['unrestricted_helper_count_width_minimum'])
        self.assertEqual(fibers['lower_bounds'],{})
        half=next(c for c in evidence['components'] if c['id']=='half-adder-three-contract-frontier')
        self.assertEqual(half['lower_bounds'],half['upper_bounds'])
        self.assertEqual(half['lower_bounds']['exact'],[4,6,16])
        self.assertEqual(half['lower_bounds']['strict_uniform'],[5,6,16])
        self.assertTrue(half['strict_division_helper_minimum_proved'] and half['strict_padding_dominated_by_exact'])
        self.assertEqual(half['primitive_consumers'],[])
        blocks=next(c for c in evidence['components'] if c['id']=='functional-block-program-semantics')
        self.assertTrue(blocks['semantic_verification'])
        self.assertFalse(blocks['strict_division_helper_minimum_proved'])
        self.assertEqual(blocks['lower_bounds'],{})
        adder=next(c for c in evidence['components'] if c['id']=='full-adder-three-contract-frontier')
        self.assertEqual(adder['lower_bounds'],adder['upper_bounds'])
        self.assertEqual(adder['lower_bounds']['exact'],[6,10,30])
        self.assertEqual(adder['lower_bounds']['strict_uniform'],[7,10,30])
        self.assertTrue(adder['strict_division_helper_minimum_proved'] and adder['strict_padding_dominated_by_exact'])
        self.assertEqual(adder['primitive_consumers'],[])
        self.assertIn('Complete mixed-row refinement is recorded',adder['scope'])
        clausal=next(c for c in evidence['components'] if c['id']=='complete-single-clause-ilp-frontend')
        self.assertEqual(set(clausal['primitive_consumers']),{'L02-sat','L02-3sat','L02P-sat'})
        self.assertIn('Genuine mixed arithmetic inputs are explicitly unsupported',clausal['scope'])
        self.assertFalse(clausal['full_primitive_optimality'])
        normalization=next(c for c in evidence['components'] if c['id']=='signed-weighted-row-normalization')
        self.assertEqual(set(normalization['primitive_consumers']),{'L02-sat','L02-3sat','L02P-sat'})
        compact=next(c for c in evidence['components'] if c['id']=='subset-ilp-compact-boundaries')
        self.assertTrue(compact['coordinatewise_compaction_dominance'])
        ilp_ids={e['id'] for e in registry()['implementations'] if e['function']=='subset_to_ilp'}
        self.assertEqual(set(compact['primitive_consumers']),ilp_ids)
        self.assertEqual(len(ilp_ids),6)
        production=next(c for c in evidence['components'] if c['id']=='subset-polarity-production-selector')
        self.assertTrue(production['payload_dominance_proved'])
        self.assertFalse(production['full_primitive_optimality'])
        self.assertEqual(set(production['primitive_consumers']),ilp_ids)
        self.assertEqual(production['upper_bounds']['unit_mode_rhs_bits'],2)
        graph=next(c for c in evidence['components'] if c['id']=='subset-polarity-graph-optima')
        self.assertTrue(graph['fixed_row_polarity_optimality'])
        self.assertEqual(graph['lower_bounds'],graph['upper_bounds'])
        self.assertIn('checked greedy improvement can miss',graph['scope'])
        cardinal=next(c for c in evidence['components'] if c['id']=='cardinality-polarity-complete-frontier')
        self.assertTrue(cardinal['complete_cardinality_polarity_frontier'])
        formats=next(c for c in evidence['components'] if c['id']=='binary-ilp-model-and-format-minima')
        self.assertTrue(formats['conditional_constant_format_minima'])
        self.assertEqual(formats['lower_bounds'],formats['upper_bounds'])
        self.assertEqual(formats['lower_bounds']['false'],[0,1,0,1,1,1])
        duality=next(c for c in evidence['components'] if c['id']=='graph-subset-duality-semantics')
        expected_subset_ids={e['id'] for e in registry()['implementations'] if e['function']=='subset_duality'}
        self.assertEqual(set(duality['primitive_consumers']),expected_subset_ids)
        self.assertEqual(len(expected_subset_ids),6)
        codec=next(c for c in evidence['components'] if c['id']=='graph-subset-fixed-codec-optimum')
        self.assertTrue(codec['fixed_codec_optimality'])
        self.assertTrue(codec['strict_factor_excluded_on_positive_fixed_codec_instances'])
        self.assertEqual(codec['lower_bounds'],codec['upper_bounds'])
        self.assertEqual(codec['applicable_contracts'],['exact'])
        self.assertIn('independent of k',codec['scope'])
        self.assertIn('Decision equivalence or aggregate counts alone',codec['scope'])
        formats=next(c for c in evidence['components'] if c['id']=='graph-subset-retained-format-coordinates')
        self.assertTrue(formats['retained_format_optimality'])
        self.assertFalse(formats['fixed_codec_optimality'])
        costs=next(c for c in evidence['components'] if c['id']=='hamiltonian-tsp-format-frontiers')
        self.assertTrue(costs['format_optimality_proved'])
        self.assertEqual(costs['primitive_consumers'],['H05','H05Z'])
        self.assertEqual(costs['lower_bounds'],costs['upper_bounds'])
        self.assertIn('not a minimum over all metric TSP encodings',costs['scope'])
        support=next(c for c in evidence['components'] if c['id']=='tight-tsp-support-count-transfer')
        self.assertTrue(support['semantic_verification'])
        self.assertFalse(support['format_optimality_proved'])
        split=next(c for c in evidence['components'] if c['id']=='directed-hamiltonian-split-semantics')
        self.assertTrue(split['semantic_verification'] and split['vertex_parameters_verified'])
        self.assertTrue(split['edge_parameters_verified'] and split['exact_parameters_verified'])
        self.assertEqual(split['primitive_consumers'],['H02'])
        template=next(c for c in evidence['components'] if c['id']=='uniform-cycle-template-size')
        self.assertTrue(template['template_optimality_proved'] and template['vertex_coordinate_optimal'])
        self.assertTrue(template['edge_coordinate_optimal'])
        self.assertEqual(template['lower_bounds'],template['upper_bounds'])
        self.assertEqual(template['lower_bounds'],dict(vertices='3*n',edges='2*n+m',vertices_per_copy=3,internal_edges_per_copy=2))
        self.assertEqual(template['applicable_contracts'],['decision','exact','positive_uniform'])
        edge=next(c for c in evidence['components'] if c['id']=='uniform-template-unordered-edge-counts')
        self.assertTrue(edge['semantic_verification'] and edge['exact_parameters_verified'])
        self.assertFalse(edge['optimality_proved'])
        self.assertEqual(edge['upper_bounds'],dict(vertices='n*k',edges='n*e_template+m'))
        orbit=next(c for c in evidence['components'] if c['id']=='hamiltonian-matrix-orbit-counts')
        self.assertTrue(orbit['source_computable_factor_proved'] and orbit['runtime_tagged_witnesses'])
        self.assertFalse(orbit['registry_count_recovery_upgrade_pending'])
        self.assertTrue(report['runtime_hamiltonian_registry_admitted'])
        self.assertEqual(len(orbit['primitive_consumers']),6)
        self.assertEqual(orbit['factors']['undirected_unrooted'],'2*n')
        bidirected=next(c for c in evidence['components'] if c['id']=='bidirected-hamiltonian-count-and-vertices')
        self.assertTrue(bidirected['vertex_coordinate_optimal'] and bidirected['runtime_tagged_witnesses'])
        self.assertFalse(bidirected['registry_count_recovery_upgrade_pending'])
        self.assertFalse(bidirected['edge_coordinate_optimal'] or bidirected['full_primitive_optimality'])
        self.assertEqual(bidirected['primitive_consumers'],['H04D'])
        hamiltonian=next(c for c in evidence['components'] if c['id']=='hamiltonian-position-matrix-semantics')
        self.assertTrue(hamiltonian['semantic_verification'] and hamiltonian['exact_parameters_verified'])
        self.assertFalse(hamiltonian['optimality_proved'])
        self.assertEqual(hamiltonian['lower_bounds'],{})
        self.assertEqual(set(hamiltonian['primitive_consumers']),{'H01-dhc-sat','H01-dhc-3sat','H01-uhc-sat','H01-uhc-3sat'})
        layout=next(c for c in evidence['components'] if c['id']=='or4-independent-compiler-layout')
        self.assertTrue(layout['independent_template_optimality'] and layout['strict_padding_dominated_by_exact'])
        self.assertFalse(layout['full_primitive_optimality'] or layout['full_route_optimality'])
        self.assertEqual(layout['lower_bounds'],layout['upper_bounds'])
        self.assertEqual(layout['lower_bounds']['strict_uniform'],['n+m+1','4*m','10*m'])
        retained=next(c for c in evidence['components'] if c['id']=='or4-projection-helpers')
        self.assertTrue(retained['decision_size_optimal'])
        self.assertTrue(retained['exact_clause_optimal'] and retained['strict_uniform_clause_optimal'])
        self.assertEqual(retained['lower_bounds']['positive_uniform_clauses'],4)
        self.assertTrue(retained['exact_size_optimal'] and retained['strict_uniform_size_optimal'] and retained['occurrence_coordinate_optimal'])
        self.assertEqual(retained['lower_bounds']['positive_uniform_occurrences'],10)
        self.assertEqual(retained['lower_bounds']['exact'],[5,4,10])
        self.assertEqual(retained['lower_bounds']['strict_uniform'],[6,4,10])
        self.assertEqual(retained['lower_bounds']['decision'],[5,2,6])
        self.assertEqual(set(retained['primitive_consumers']),
            {r['id'] for r in registry()['implementations'] if r['function']=='cnf_to_3cnf'})
        or4=next(c for c in evidence['components'] if c['id']=='isolated-or4-simultaneous-size')
        self.assertEqual(or4['lower_bounds'],dict(decision=[0,0,0],exact=[5,3,6],strict_uniform=[6,3,6]))
        self.assertTrue(or4['variable_coordinate_optimal'] and or4['clause_coordinate_optimal'] and or4['occurrence_coordinate_optimal'])
        isolated=next(c for c in evidence['components'] if c['id']=='isolated-or5-variable-coordinate')
        self.assertTrue(isolated['variable_coordinate_optimal'])
        self.assertTrue(isolated['clause_coordinate_optimal'])
        self.assertEqual(isolated['lower_bounds']['clauses'],4)
        self.assertEqual(isolated['lower_bounds']['occurrences'],9)
        self.assertEqual(isolated['lower_bounds']['occurrences_with_a_unit'],9)
        self.assertTrue(isolated['occurrence_coordinate_optimal'])
        self.assertEqual(isolated['lower_bounds']['exact'],[6,4,9])
        self.assertEqual(isolated['lower_bounds']['strict_uniform'],[7,4,9])
        parity=next(c for c in evidence['components'] if c['id']=='retained-parity-minimum-variable-frontier')
        self.assertTrue(parity['minimum_variable_pareto_proved'])
        self.assertTrue(parity['unrestricted_helper_count_width_minimum'])
        self.assertEqual(parity['lower_bounds']['exact_at_minimum_N'],[5,8,24])
        self.assertEqual(parity['lower_bounds']['strict_uniform_at_minimum_N'],[6,8,24])
        self.assertEqual(parity['attained_factors'],[1,2])
        self.assertEqual(parity['primitive_consumers'],[])
        self.assertIn('Larger-helper M/L tradeoffs',parity['scope'])
        for component in evidence['components']:
            self.assertEqual(component['evidence'],'kernel_checked_component')
            self.assertFalse(component['full_primitive_optimality'])
            self.assertFalse(component['full_route_optimality'])
            self.assertEqual(component.get('strict_division_helper_minimum_proved',False),component['id'] in
                {'or4-projection-helpers','or4-independent-compiler-layout',
                 'full-adder-three-contract-frontier','half-adder-three-contract-frontier',
                 'retained-parity-minimum-variable-frontier','all-helper-projected-ilp-row-minimum',
                 'projected-ilp-complete-field-pareto'})

    def test_clique_numeric_route_frontier_retains_width_item_tradeoffs(self):
        from np.families.partitions import CliquePartition
        from np.graphs import Graph
        from np.lab import oracle_models
        from np.research.clique_partitions.numeric_frontier import route_frontier, size_vector

        source = CliquePartition(Graph(5, ((0, 1),), False), 2)
        self.assertEqual(list(oracle_models(source)), [])
        for endpoint, expected in {
            'subset-sum': {(102, 134, 134, 13802), (98, 135, 135, 13365)},
            'knapsack': {(102, 134, 134, 134, 134, 27604), (98, 135, 135, 135, 135, 26730)},
            'partition': {(103, 134, 13802), (99, 135, 13365)},
        }.items():
            with self.subTest(endpoint=endpoint):
                front = route_frontier(source, endpoint)
                self.assertEqual(set(front), {'direct','compact','compactThree','directChain','compactChain'})
                self.assertEqual({size_vector(endpoint, r.target) for r in front.values()}, expected)

    def test_optional_hamiltonian_fibers(self):
        from np.graphs import GraphSize, cycles
        from np.model import CNF
        from np.reductions import count_factor, decode_with_tag, encode_with_tag, identity, recover_count
        from np.research.hamiltonian_ports.optional_fibers import (
            OptionalPorts, block_factor, certified_factor, through_prefix, weight)
        from np.research.hamiltonian_ports.terminal import DHC, build
        from np.research.hamiltonian_ports.verify_optional_fibers import TERNARY, XOR, block

        # Two assignments have four tours in total, yet no uniform divisor.
        uneven = CNF(1, ((1, 1, 1, -1),))
        self.assertEqual([weight(uneven, (b,)) for b in (False, True)], [1, 3])
        self.assertIsNone(certified_factor(uneven))
        self.assertIsNone(block_factor(CNF(1, ((1, -1),))))
        self.assertEqual(block_factor(CNF(1, ((1, -1), (-1, 1)))), 1)
        self.assertIsNone(certified_factor(CNF(11, (tuple(range(1, 12)),))))
        self.assertEqual(certified_factor(CNF(11, (tuple(range(1, 12)), ()))), 1)
        self.assertEqual(block_factor(CNF(12, block(tuple(range(1, 13))))), 2**55)
        self.assertEqual(block_factor(CNF(4, block((1, 2, 3)) + block((1, 2, 4)))), 4)
        for d in (False, True):
            codec = OptionalPorts(uneven, undirected=d)
            self.assertEqual(len(set(cycles(codec.route.target))), 4)
            with self.assertRaises(ValueError):
                codec.counted()
            for tag in (-1, True, 1):
                with self.assertRaises(ValueError):
                    codec.encode((False,), tag)
            with self.assertRaises(ValueError):
                codec.decode(())
            for p, q in ((XOR, 1), (TERNARY, 2), (CNF(2, ((1, 1), (1, 1))), 4)):
                r = OptionalPorts(p, undirected=d).counted()
                self.assertEqual(count_factor(r), q)
                targets = set(cycles(r.target))
                for y in targets:
                    self.assertEqual(encode_with_tag(r, *decode_with_tag(r, y)), y)
                self.assertEqual(recover_count(r, len(targets)), len({r.decode(y) for y in targets}))
        r = through_prefix(identity(TERNARY), DHC)
        self.assertEqual(r.target.size, GraphSize(41, 91))
        self.assertEqual(build(TERNARY, DHC, contract='strict_division').target.size, GraphSize(107, 220))
        # Repeated occurrences vanish under normalization. Recompute the divisor.
        self.assertEqual(count_factor(through_prefix(identity(CNF(1, ((1, 1),))), DHC)), 1)

    def test_terminal_hamiltonian_contracts(self):
        from np.graphs import GraphSize, cycles
        from np.hamiltonian import cnf_to_directed_cycle
        from np.model import CNF
        from np.reductions import decode_with_tag, encode_with_tag, recover_count
        from np.research.hamiltonian_ports.terminal import build, through_prefix, DHC, UHC, TSP, ONE

        p = CNF(3, ((1, 2, 3),))
        self.assertEqual(cnf_to_directed_cycle(p).target.size, GraphSize(120, 247))
        for mode, expected, size in (
                ('decision', 12, GraphSize(20, 43)), ('exact', 7, GraphSize(65, 133)),
                ('strict_division', 14, GraphSize(68, 139))):
            route = build(p, DHC, contract=mode)
            self.assertEqual(route.target.size, size)
            actual = set(cycles(route.target))
            self.assertEqual(len(actual), expected)
            self.assertEqual(len({route.decode(y) for y in actual}), 7)
            if mode == 'decision':
                with self.assertRaises(ValueError):
                    recover_count(route, expected)
            else:
                self.assertEqual(recover_count(route, expected), 7)
                for y in actual:
                    self.assertEqual(encode_with_tag(route, *decode_with_tag(route, y)), y)
        self.assertEqual(build(CNF(0, ()), UHC).target.size, GraphSize(3, 3))
        self.assertEqual(build(CNF(1, ((),)), DHC).target.size, GraphSize(0, 0))
        compact = build(p, ONE).target
        self.assertEqual((compact.nvars, len(compact.clauses)), (8, 4))
        self.assertEqual(build(p, TSP).target.parameters['integer_payload_bits'], 18916)
        with self.assertRaises(ValueError):
            through_prefix(route, UHC)
        with self.assertRaises(ValueError):
            build(p, DHC, metric=True)
        with self.assertRaises(ValueError):
            build(p, DHC, contract='unknown')

    def test_required_maxsat_clause_frontier(self):
        from np.model import CNF
        from np.reductions import identity, recover_count
        from np.research.maxsat.clause_frontier import build, minimal_rows, through_prefix
        from np.research.maxsat.verify_clause_frontier import inventory

        p = CNF(3, ((1, 1), (2, 1), (-2, 2), (1,), (-2,)), width_bound=3)
        words = [(True, False, x) for x in (False, True)]
        for weighted in (False, True):
            for mode, factor in (('exact', 1), ('strict_division', 2)):
                prefix = identity(p, problem_id='3sat')
                r = through_prefix(prefix, weighted=weighted, contract=mode)
                self.assertEqual(r.target.cnf, CNF(2 + factor, ((-2,), (1,)), width_bound=3))
                self.assertEqual(inventory(r, words), 2 * factor)
                if factor == 2:
                    with self.assertRaises(ValueError):
                        recover_count(r, 3)
                    with self.assertRaises(ValueError):
                        through_prefix(r)
        self.assertEqual(minimal_rows(CNF(1, ((1,), (), (-1,)))), ((),))
        self.assertEqual(minimal_rows(CNF(1, ((1, -1),))), ())
        # Resolution can beat subsumption alone when no critical words exist.
        pair = CNF(2, ((1, 2), (1, -2)))
        self.assertEqual(len(minimal_rows(pair)), 2)
        self.assertEqual(inventory(build(pair), [(True, False), (True, True)]), 2)
        with self.assertRaises(ValueError):
            build(CNF(4, ((1, 2, 3, 4),)), source_id='3sat')
        with self.assertRaises(ValueError):
            build(p, contract='unknown')

    def test_mixed_radix_route_size_and_orientation_contracts(self):
        from itertools import product

        from np.model import CNF
        from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
        from np.research.mixed_radix.numeric_routes import build, route_frontier, vector

        source = CNF(2, ((1,), (-1, 2)))
        for endpoint, expected in {
            'subset-sum': (5, 5, 6, 31),
            'knapsack': (5, 5, 5, 6, 6, 62),
            'partition': (6, 5, 30),
            'oriented-partition': (6, 5, 30),
        }.items():
            with self.subTest(endpoint=endpoint):
                front = route_frontier(source, endpoint, source_id='3sat')
                self.assertEqual(list(front), ['mixed'])
                chosen = front['mixed']
                self.assertEqual(vector(endpoint, chosen.target), expected)
                masks = set(product((False, True), repeat=expected[0]))
                models = {word for word in masks if chosen.target.accepts(word)}
                factor = 2 if endpoint == 'oriented-partition' else 1
                self.assertEqual(count_factor(chosen), factor)
                self.assertEqual(recover_count(chosen, len(models)), 1)
                for tag in range(factor):
                    image = encode_with_tag(chosen, (True, True), tag)
                    self.assertIn(image, models)
                    self.assertEqual(decode_with_tag(chosen, image), ((True, True), tag))
        empty = build(CNF(0, ()), 'oriented-partition')
        false = build(CNF(0, ((),)), 'oriented-partition')
        self.assertEqual(count_factor(empty), 1)
        self.assertTrue(empty.target.accepts(()))
        self.assertEqual(count_factor(false), 2)
        self.assertFalse(any(false.target.accepts((bit,)) for bit in (False, True)))

    def test_clique_mixed_portfolio_changes_the_winning_prefix(self):
        from np.families.partitions import CliquePartition
        from np.graphs import Graph
        from np.lab import oracle_models
        from np.reductions import count_factor, decode_with_tag, encode_with_tag
        from np.research.clique_partitions.mixed_numeric_portfolio import positional_frontier, positional_plans, route_frontier
        from np.research.clique_partitions.verify_mixed_numeric import tradeoff
        from np.research.mixed_radix.numeric_routes import vector

        source = tradeoff()
        plans = positional_plans(source, 'partition')
        self.assertEqual(len(plans), 16)
        expected = {
            ('direct', 'uniform'): (124, 163, 20212),
            ('compactThree', 'uniform'): (123, 169, 20787),
            ('direct', 'mixed'): (66, 91, 6006),
            ('compactThree', 'mixed'): (89, 123, 10947),
        }
        for key, size in expected.items():
            self.assertEqual(vector('partition', plans[key].target), size)
        full = positional_frontier(source, 'partition')
        smaller = positional_frontier(source, 'partition', mixed_only=True)
        self.assertEqual(tuple(full), (('direct', 'mixed'), ('compact', 'mixed')))
        self.assertEqual(tuple(smaller), tuple(full))
        raw = positional_frontier(source, 'oriented-partition', divisor=2)
        self.assertEqual(tuple(raw), tuple(full))
        self.assertEqual(positional_plans(source, 'oriented-partition', divisor=1), {})
        witnesses = tuple(oracle_models(source))
        self.assertEqual(len(witnesses), 6)
        for key, r in full.items():
            self.assertEqual(count_factor(r), 1)
            self.assertEqual(count_factor(raw[key]), 2)
            for w in witnesses:
                self.assertEqual(r.decode(r.encode(w)), w)
                self.assertEqual({decode_with_tag(raw[key], encode_with_tag(raw[key], w, tag)) for tag in (0, 1)},
                                 {(w, 0), (w, 1)})
        empty = CliquePartition(Graph(0, (), False), 0)
        self.assertEqual(positional_plans(empty, 'oriented-partition', divisor=2), {})
        self.assertTrue(positional_frontier(empty, 'oriented-partition', divisor=1))
        cube = CliquePartition(Graph(3, ((0, 1), (0, 2), (1, 2)), False), 2)
        self.assertEqual(list(route_frontier(cube, 'subset-sum')), [('cube', 'exact')])

    def test_one_hot_guards_make_short_walk_prefix_parsimonious(self):
        from np.families.walks import LongestWalk
        from np.lab import models
        from np.model import CNF
        from np.reductions import cnf_to_3cnf, count_factor, recover_count
        from np.research.long_walks.narrow_frontier import factor_two, frontier, plans, size
        from np.research.long_walks.verify_narrow_frontier import chain
        from np.research.mixed_radix.guarded_prefix import build

        free = CNF(4, ((1, 2, 3, 4),))
        with self.assertRaises(ValueError):
            build(free)
        self.assertEqual(len(tuple(models(free))), 15)
        self.assertEqual(len(tuple(models(cnf_to_3cnf(free, parsimonious=False).target))), 24)
        for n, expected, kept in (
            (4, ((20,80,168,3), (20,80,168,3), (20,88,184,3)), ('compact','guarded')),
            (5, ((35,168,351,3), (35,173,361,3), (35,193,401,3)), ('compact',)),
        ):
            with self.subTest(order=n):
                p = LongestWalk(chain(n, False), n)
                routes = plans(p)
                vectors = {name: size(r) for name, r in routes.items()}
                self.assertEqual(tuple(vectors.values()), expected)
                self.assertEqual(frontier(vectors), kept)
                for r in routes.values():
                    target = set(models(r.target))
                    self.assertEqual(target, {r.encode(tuple(range(n)))})
                    self.assertEqual(count_factor(r), 1)
                    doubled = factor_two(r)
                    self.assertEqual(count_factor(doubled), 2)
                    actual = len(tuple(models(doubled.target)))
                    self.assertEqual(actual, 2)
                    self.assertEqual(recover_count(doubled, actual), 1)

    def test_complete_walk_rank_targets_are_exact_and_use_minimal_rank_fields(self):
        from np.families.walks import LongestWalk
        from np.lab import models
        from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
        from np.research.long_walks import complete_rank as sat, rank_knapsack as knapsack
        from np.research.long_walks.verify_complete_rank import canonical_words, graph

        p = LongestWalk(graph(5), 5)
        words = tuple(canonical_words(p))
        self.assertEqual(sat.count(p), 60)
        self.assertEqual(sat.cnf_vector(sat.count(p), width_three=True), (7,4,10,3))
        self.assertEqual(sat.build(p).target.clauses, ((-6,-5,-4,-3),))
        self.assertEqual(knapsack.threshold_weights(6,59), ((0,0,1,1,1,1),3))
        for build in (sat.build, lambda source, **kw: sat.build(source, width_three=True, **kw), knapsack.build):
            exact = build(p)
            two = build(p, contract='strict_division')
            self.assertEqual(count_factor(exact), 1)
            self.assertEqual(count_factor(two), 2)
            self.assertEqual({exact.encode(w) for w in words}, set(models(exact.target)))
            tagged = set(models(two.target))
            self.assertEqual(len(tagged), 120)
            self.assertEqual(recover_count(two, len(tagged)), 60)
            self.assertEqual({decode_with_tag(two,w) for w in tagged}, {(w,t) for w in words for t in (0,1)})
            self.assertEqual({encode_with_tag(two,w,t) for w in words for t in (0,1)},tagged)
        triangle = LongestWalk(graph(3), -4, 'longest-cycle')
        self.assertTrue(sat.applies(triangle))
        self.assertEqual(sat.count(triangle), 1)
        self.assertFalse(sat.applies(LongestWalk(graph(5), 4)))

    def test_complete_walk_payload_layouts_and_count_recovery(self):
        from np.families.walks import LongestWalk
        from np.lab import oracle_models
        from np.reductions import decode_with_tag, encode_with_tag, recover_count
        from np.research.long_walks import knapsack_payload
        from np.research.long_walks.verify_complete_rank import graph

        p = LongestWalk(graph(7), 7)
        witness = tuple(range(7))
        for layout, sizes in (('payload', (27,29)), ('one_bit', (28,30))):
            exact = knapsack_payload.build(p, layout=layout)
            tagged = knapsack_payload.build(p, layout=layout, contract='strict_division')
            self.assertEqual(exact.target.parameters['integer_payload_bits'], sizes[0])
            self.assertEqual(tagged.target.parameters['integer_payload_bits'], sizes[1])
            self.assertEqual(sum(1 for _ in oracle_models(exact.target)), 2520)
            raw = sum(1 for _ in oracle_models(tagged.target))
            self.assertEqual(raw, 5040)
            self.assertEqual(recover_count(tagged, raw), 2520)
            self.assertEqual(exact.decode(exact.encode(witness)), witness)
            for tag in (0,1):
                self.assertEqual(decode_with_tag(tagged, encode_with_tag(tagged, witness, tag)), (witness,tag))
        decision = knapsack_payload.build(p, contract='decision')
        self.assertEqual(decision.target.parameters['integer_payload_bits'], 2)
        self.assertTrue(p.accepts(decision.decode(())))
        for unsupported in (LongestWalk(graph(6),6), LongestWalk(graph(7),6)):
            with self.assertRaises(ValueError):
                knapsack_payload.build(unsupported)
        with self.assertRaises(ValueError):
            knapsack_payload.build(p, layout='unknown')

    def test_ranked_fifteen_guarded_source_frontiers(self):
        from dataclasses import replace
        from np.families.walks import LongestWalk
        from np.lab import oracle_models
        from np.reductions import decode_with_tag, encode_with_tag, recover_count
        from np.research.long_walks import ranked_fifteen
        from np.research.long_walks.verify_fifteen_frontier import fixtures, graph, tour, vector

        for label, p, source_id in fixtures():
            with self.subTest(source=label):
                w = tuple(range(5 if label in ('path','walkPath') else 6))
                for narrow, sizes in ((False, [6,1,4,4]), (True, [7,3,6,2])):
                    r = ranked_fifteen.build(p, width_three=narrow)
                    tagged = ranked_fifteen.build(p, width_three=narrow, contract='strict_division')
                    self.assertEqual(r.source_id, source_id)
                    self.assertEqual(vector(r.target), sizes)
                    self.assertEqual(r.decode(r.encode(w)), w)
                    self.assertEqual(sum(1 for _ in oracle_models(r.target)), 60)
                    count = sum(1 for _ in oracle_models(tagged.target))
                    self.assertEqual(count, 120)
                    self.assertEqual(recover_count(tagged, count), 60)
                    self.assertEqual(decode_with_tag(tagged, encode_with_tag(tagged,w,1)), (w,1))
        target, encode, decode = ranked_fifteen.codec(128, tagged=True)
        rank = (15 << 128)-1
        self.assertEqual(vector(target), [134,3,6,2])
        self.assertEqual(decode(encode(rank,1)), (rank,1))
        for unsupported in (LongestWalk(graph(5),4), LongestWalk(graph(6),6), replace(tour(),budget=17)):
            with self.assertRaises(ValueError):
                ranked_fifteen.build(unsupported)

    def test_ranked_choice_fifteen_cnf_and_ilp_targets(self):
        from np.lab import oracle_models
        from np.reductions import decode_with_tag, encode_with_tag, recover_count
        from np.research.ranked_choices import fifteen
        from np.research.ranked_choices.verify_fifteen import (
            DESTINATIONS, choice_fixtures, cover, expected_vector, refusals, vector,
        )

        for p, _, exponent, full in choice_fixtures():
            if not full or exponent != 2:
                continue
            source_id, plan, negate = fifteen.analyze(p)
            mask = plan.unrank(59)
            witness = tuple(not bit for bit in mask) if negate else mask
            self.assertTrue(p.accepts(witness))
            for destination in DESTINATIONS:
                exact = fifteen.build(p, destination=destination)
                strict = fifteen.build(p, destination=destination, contract='strict_division')
                self.assertEqual(exact.source_id, source_id)
                self.assertEqual(vector(exact.target), expected_vector(destination,2,1))
                self.assertEqual(vector(strict.target), expected_vector(destination,2,2))
                self.assertEqual(exact.decode(exact.encode(witness)), witness)
                self.assertEqual(decode_with_tag(strict, encode_with_tag(strict,witness,1)), (witness,1))
                self.assertEqual(sum(1 for _ in oracle_models(exact.target)), 60)
                raw = sum(1 for _ in oracle_models(strict.target))
                self.assertEqual(raw, 120)
                self.assertEqual(recover_count(strict,raw), 60)
        p = cover(128)
        _, plan, _ = fifteen.analyze(p)
        w = plan.unrank(plan.count-1)
        r = fifteen.build(p,destination='binary-ilp',contract='strict_division')
        self.assertEqual(vector(r.target),(133,1,4,1,1,134))
        self.assertEqual(decode_with_tag(r, encode_with_tag(r,w,1)), (w,1))
        for p, _, _, _ in refusals():
            with self.assertRaises(ValueError):
                fifteen.build(p)

    def test_ranked_choice_fifteen_numeric_targets(self):
        from np.optimality.proof_reuse import current_focused_receipt
        from np.reductions import count_factor, recover_count
        from np.research.ranked_choices import fifteen_numeric, verify_numeric as audit
        from np.research.ranked_choices.verify_fifteen import cover

        report = current_focused_receipt(audit.RECEIPT, audit.DECLARATIONS)
        self.assertIsNotNone(report)
        self.assertEqual(report['replay'], dict(lean_pairs=7614, target_inventories=108, large_tapes=36))
        atlas = json.loads((ROOT/'optimality_atlas.json').read_text(encoding='utf-8'))
        cells = {(c['source'],c['target']) for c in atlas['cells']
                 if 'ranked-choice-fifteen-numeric' in c.get('lean_scoped_route_components',())}
        self.assertEqual(cells, {(s,t) for s in (*audit.CHOICE_IDS,*audit.WALK_IDS)
                                 for t in audit.DESTINATIONS})
        source = cover(0)
        for destination, layout in audit.LAYOUTS:
            exact = fifteen_numeric.build(source, destination=destination, layout=layout)
            strict = fifteen_numeric.build(source, destination=destination, layout=layout,
                                           contract='strict_division')
            self.assertEqual(count_factor(exact), 1)
            self.assertEqual(count_factor(strict), 2)
            self.assertEqual(len(audit.inventory(exact.target)), 15)
            self.assertEqual(len(audit.inventory(strict.target)), 30)
            self.assertEqual(recover_count(strict, 30), 15)
            self.assertGreater(strict.target.parameters['n'], exact.target.parameters['n'])
            for reduction in (exact, strict):
                with self.assertRaises(ValueError):
                    reduction.decode((False,) * reduction.target.parameters['n'])

    def test_ranked_choice_fifteen_coloring_targets(self):
        from np.optimality.proof_reuse import current_focused_receipt
        from np.reductions import count_factor, recover_count
        from np.research.ranked_choices import fifteen_coloring, verify_color_orbits, verify_coloring as audit
        from np.research.ranked_choices.verify_fifteen import cover

        report = current_focused_receipt(audit.RECEIPT, audit.DECLARATIONS)
        self.assertIsNotNone(report)
        orbits = current_focused_receipt(verify_color_orbits.RECEIPT, verify_color_orbits.DECLARATIONS)
        self.assertIsNotNone(orbits)
        self.assertEqual(orbits['replay'], dict(edge_profiles=73, edgeless_profiles=7,
                                              normalized_witnesses=521, labeled_roundtrips=2010))
        self.assertEqual(report['replay'], dict(lean_pairs=6540, target_inventories=66, large_tapes=20,
                                                python_large_tapes=4, impossible_exact_profiles=6))
        with self.assertRaises(ValueError):
            fifteen_coloring.build(cover(0))
        for b in (0,1):
            p = cover(b)
            for norm in (False, True):
                strict = fifteen_coloring.build(p, normalized=norm, contract='strict_division')
                f = 2 if not norm and b == 0 else 3
                self.assertEqual(count_factor(strict), f)
                self.assertEqual(len(audit.inventory(strict.target)), f*(15<<b))
                self.assertEqual(recover_count(strict,f*(15<<b)), 15<<b)
                if b or norm:
                    exact = fifteen_coloring.build(p, normalized=norm)
                    self.assertEqual(len(audit.inventory(exact.target)), 15<<b)
                    self.assertEqual(len(strict.target.graph.edges), len(exact.target.graph.edges))

    def test_ranked_choice_fifteen_subset_targets(self):
        from np.optimality.proof_reuse import current_focused_receipt
        from np.reductions import count_factor, recover_count
        from np.research.ranked_choices import (
            fifteen_clique_frontier, fifteen_subset, fifteen_subset_frontier as frontier,
            verify_clique_frontier, verify_subset_frontier, verify_subsets as audit,
        )
        from np.research.ranked_choices.verify_fifteen import cover

        report = current_focused_receipt(audit.RECEIPT, audit.DECLARATIONS)
        self.assertIsNotNone(report)
        self.assertEqual(report['replay'], dict(lean_pairs=16740, target_inventories=228,
                                                lean_large_tapes=0, python_large_tapes=72, sparse_cases=747))
        for b, exact_n, strict_n in ((0,4,6),(1,6,7),(2,7,7),(3,7,9)):
            p = cover(b)
            for kind in audit.DESTINATIONS:
                exact = fifteen_subset.build(p,kind=kind)
                strict = fifteen_subset.build(p,kind=kind,contract='strict_division')
                self.assertEqual(exact.target.graph.nvertices,exact_n)
                self.assertEqual(strict.target.graph.nvertices,strict_n)
                self.assertEqual(count_factor(exact),1)
                self.assertEqual(count_factor(strict),2)
                self.assertEqual(len(audit.inventory(exact.target)),15<<b)
                self.assertEqual(len(audit.inventory(strict.target)),30<<b)
                self.assertEqual(recover_count(strict,30<<b),15<<b)

        frontier_report = current_focused_receipt(verify_subset_frontier.RECEIPT, verify_subset_frontier.DECLARATIONS)
        self.assertIsNotNone(frontier_report)
        self.assertEqual(verify_subset_frontier.exhaustive_small(),33868)
        for kind in verify_subset_frontier.DESTINATIONS:
            self.assertEqual(frontier.build(cover(2),kind=kind,max_vertices=6),())
            exact = frontier.build(cover(2),kind=kind,max_vertices=59)
            strict = frontier.build(cover(3),kind=kind,max_vertices=23,contract='strict_division')
            self.assertEqual([(r.target.graph.nvertices,len(r.target.graph.edges),count_factor(r)) for r in exact],
                             [(7,3,1),(17,2,1),(59,0,1)])
            self.assertEqual([(r.target.graph.nvertices,len(r.target.graph.edges),count_factor(r)) for r in strict],
                             [(9,3,2),(15,1,131),(23,0,69888)])
            for r in (*exact,*strict):
                q = 60 if r.counting == 'bijective' else 120
                self.assertEqual(recover_count(r,verify_subset_frontier.shape_count(r.target)),q)
        with self.assertRaises(ValueError):
            frontier.build(cover(2),kind='clique',max_vertices=59)
        clique_report = current_focused_receipt(verify_clique_frontier.RECEIPT,verify_clique_frontier.DECLARATIONS)
        self.assertIsNotNone(clique_report)
        self.assertEqual(clique_report['replay']['labeled_graphs_through_six'],33868)
        self.assertEqual(clique_report['replay']['named_optimal_targets'],69)
        self.assertEqual(clique_report['replay']['capacity_profiles'],len(verify_clique_frontier.CAPACITY_PROFILES))
        self.assertEqual(verify_clique_frontier.check_no_search(),9)
        self.assertEqual(clique_report['replay']['sixty_budget_profiles'],2440)
        self.assertEqual(verify_clique_frontier.check_budgets(verify_clique_frontier.SIXTY_ORDERS,2),2440)
        self.assertEqual(clique_report['replay']['one_twenty_budget_profiles'],5808)
        self.assertEqual(clique_report['replay']['one_twenty_lean_pairs'],5280)
        self.assertEqual(verify_clique_frontier.check_budgets(verify_clique_frontier.ONE_TWENTY_ORDERS,3),5808)
        self.assertLessEqual(verify_clique_frontier.check_sparse_search(),24)
        exact = fifteen_clique_frontier.build(cover(0),max_vertices=14,max_edges=6)
        self.assertEqual([[r.target.graph.nvertices,len(r.target.graph.edges)] for r in exact],
                         [[4,6],[7,5],[9,4],[10,3],[12,2],[13,1],[14,0]])
        for r in exact:
            self.assertEqual(recover_count(r,len(set(verify_clique_frontier._oracle(r.target)))),15)
        strict = fifteen_clique_frontier.build(cover(0),max_vertices=6,max_edges=15,contract='strict_division')
        self.assertEqual([(r.target.graph.nvertices,len(r.target.graph.edges),count_factor(r)) for r in strict],
                         [(6,12,2)])
        strict = fifteen_clique_frontier.build(cover(0),max_vertices=29,max_edges=12,contract='strict_division')
        self.assertEqual(tuple((r.target.graph.nvertices,len(r.target.graph.edges)) for r in strict),
                         verify_clique_frontier.STRICT_FIFTEEN)
        for r in strict:
            self.assertEqual(count_factor(r),2)
            self.assertEqual(len(set(verify_clique_frontier._oracle(r.target))),30)

    def test_longest_cycle_large_layouts_accept_the_triangle_witness(self):
        from np.families.walks import LongestWalk
        from np.graphs import Graph
        from np.lab import oracle_models
        from np.reductions import count_factor
        from np.registry import registry
        from np.research.clique_partitions.verify_partition_cnf import image
        from np.research.long_walks import registered_walk_routes
        from np.routing import build_route, route_registry

        p = LongestWalk(Graph(3,((0,1),(0,2),(1,2)),False),3,'longest-cycle')
        source = set(oracle_models(p))
        self.assertEqual(source,{(0,1,2)})
        routes = [r for r in registered_walk_routes.selected(registry(),route_registry())
                  if r['source']==p.kind and registered_walk_routes.base.large_layout(r)]
        self.assertEqual(len(routes),7)
        for row in routes:
            with self.subTest(route=row['id']):
                built = build_route(row['id'],p)
                self.assertEqual(count_factor(built),1)
                self.assertEqual(len(image(built,source)),1)

    def test_composition_evidence_covers_empty_blocks_zero_domains_and_shared_phase(self):
        report=json.loads((ROOT/'formal/verification.json').read_text(encoding='utf-8'))
        self.assertEqual(report['composition_cross_language'],dict(mixed_radix_valuations=1555,enumeration_profiles=85,
            enumeration_valuations=259,glued_valuations=11310,valid_glued_models=777,shared_phase_tags=1554,
            width_formulas=1893,width_valuations=15144,or4_valuations=128,pure_valuations=15,
            route_instances=5,route_valuations=140))
        required={'NPFormal.UniformReduction.trans','NPFormal.PrivateBlocks.glueUniform',
            'NPFormal.PrivateBlocks.glueExact','NPFormal.PrivateBlocks.count_uniform',
            'NPFormal.PrivateBlocks.shared_phase_count','NPFormal.LayoutCosts.aggregate_lower',
            'NPFormal.WidthObstruction.full_capacity_impossible','NPFormal.OR4Bounds.minimum_strict_helpers'}
        self.assertTrue(required<=set(report['audited_declarations']))

    def test_palomar_adoption_is_pinned_and_its_decision_chain_is_not_counted(self):
        from itertools import product
        from np import CNF
        review=json.loads((ROOT/'formal/UPSTREAM_REVIEW.json').read_text(encoding='utf-8'))['additional_repositories']
        item=next(r for r in review if r['repository'].endswith('/NPCompleteness-Lean4'))
        self.assertEqual(item['commit'],'3e603e795b44fedcf7d6dd65b7d1e30547ead925')
        self.assertFalse(item['full_upstream_np_completeness_imported'])
        for source in item['adopted']:
            self.assertFalse(source['modified'])
            self.assertEqual(hashlib.sha256((ROOT/'formal'/source['local_copy']).read_bytes()).hexdigest(),source['sha256'])
        self.assertEqual(hashlib.sha256((ROOT/'formal'/item['license']['retained_copy']).read_bytes()).hexdigest(),item['license']['sha256'])
        self.assertEqual(hashlib.sha256((ROOT/'formal'/item['registry']['retained_record']).read_bytes()).hexdigest(),item['registry']['sha256'])
        for adapted in item['adapted_size_arguments']:
            self.assertEqual(hashlib.sha256((ROOT/'formal'/adapted['retained_reference']).read_bytes()).hexdigest(),adapted['sha256'])
        example=item['counting_counterexample'];s=example['source'];t=example['target']
        source=CNF(s['nvars'],tuple(map(tuple,s['clauses'])))
        target=CNF(t['nvars'],tuple(map(tuple,t['clauses'])))
        counts=[]
        for boundary in product((False,True),repeat=source.nvars):
            count=sum(target.accepts(boundary+extra) for extra in product((False,True),repeat=target.nvars-source.nvars))
            self.assertEqual(bool(count),source.accepts(boundary))
            counts.append(count)
        self.assertEqual(counts,[0,1,1,2])
        self.assertEqual(sum(counts),example['target_count'])
        self.assertEqual(sum(source.accepts(w) for w in product((False,True),repeat=source.nvars)),example['source_count'])

    def test_all_inventory_records_and_625_cells_have_explicit_parsimony_status(self):
        with (ROOT/'parsimony_inventory.csv').open(encoding='utf-8',newline='') as f:rows=list(csv.DictReader(f))
        expected=json.loads((ROOT/'inventory_summary.json').read_text(encoding='utf-8'))['source_records']
        self.assertEqual(len(rows),expected);self.assertEqual(len({r['record_id'] for r in rows}),expected)
        data=json.loads((ROOT/'parsimony_audit.json').read_text(encoding='utf-8'))
        self.assertEqual(len(data['cells']),625);self.assertEqual(sum(data['counts'].values()),625)
        from np.registry import registry
        self.assertEqual(data['active_contiguous_k'],registry()['frontier']['implemented_k'])
        self.assertEqual(data['ordinary_raw_contiguous_k'],12)
        self.assertEqual(data['count_recovery_square']['count_recovery_covered_cells'],625)
        self.assertEqual(data['exact_variant_square']['parsimony_covered_cells'],625)
        self.assertFalse(data['raw_square_25_ordinary_parsimony_possible'])
        cell=next(c for c in data['cells'] if (c['source'],c['target'])==('sat','3-coloring'))
        self.assertEqual(cell['status'],'proved_impossible_under_raw_witness_convention')
        self.assertEqual(sum(r['status']=='active_count_tested_square' for r in rows),data['active_contiguous_k'])


if __name__=='__main__':unittest.main()
