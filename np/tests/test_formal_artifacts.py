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
        from np.routing import route_registry
        by_id={route['id']: (route['source'],route['target']) for route in route_registry()['routes']}
        annotated={identifier: (cell['source'],cell['target']) for cell in atlas['cells']
                   for identifier in cell.get('lean_verified_exact_routes',[])}
        self.assertEqual(annotated,{identifier: by_id[identifier]
            for group in (route_semantics,graph_semantics,csp_semantics,subset_semantics,destination_semantics,
                          cover_semantics,map_semantics)
            for identifier in group['exact_routes']})
        primitives={row['id']: row for row in atlas['primitives']}
        self.assertIn('exact-cover-private-agreement',primitives['X01']['lean_scoped_components'])
        self.assertIn('exact-cover-separated-ilp-columns',primitives['X03']['lean_scoped_components'])
        self.assertIn('exact-cover-one-hot-cnf-columns',primitives['X02-sat']['lean_scoped_components'])
        for identifier in ('RB01-dhp','RB01-uhp'):
            self.assertIn('hamiltonian-path-fixed-attachments',primitives[identifier]['lean_scoped_components'])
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
            self.assertEqual(component['strict_division_helper_minimum_proved'],component['id'] in
                {'or4-projection-helpers','or4-independent-compiler-layout',
                 'full-adder-three-contract-frontier','half-adder-three-contract-frontier',
                 'retained-parity-minimum-variable-frontier','all-helper-projected-ilp-row-minimum',
                 'projected-ilp-complete-field-pareto'})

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
