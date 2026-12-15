"""Attach current, scoped Lean evidence to shared optimality components.

A local theorem never upgrades a primitive or composed cell to global optimality.
"""
import hashlib
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]



def current_focused_receipt(receipt_path, declarations):
    path = ROOT / receipt_path
    if not path.is_file():
        return None
    receipt = json.loads(path.read_text(encoding='utf-8'))
    hashes = receipt.get('sha256', {})
    checked = receipt.get('audited_declarations', {})
    if not receipt.get('successful') or not hashes or not set(declarations) <= checked.keys():
        return None
    if all((ROOT / name).is_file() and hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest
           for name, digest in hashes.items()):
        return receipt
    return None


def hamiltonian_arc_components(data):
    rows = [r for r in data['implementations']
            if (r.get('id'),r.get('function')) in (('H04D','undirected_to_directed'),
                                                 ('H04F','undirected_to_directed_counted'))
            and r.get('status') == 'tested' and r.get('counting') == 'constant_factor']
    proof_path = 'results/hamiltonian-arc-support-lean.json'
    proofs = ('NPFormal.SupportedArcs.supportCodec', 'NPFormal.SupportedArcs.support_minimum',
              'NPFormal.SupportedArcs.support_symmetric', 'NPFormal.SupportedArcs.h04d_strict_factor',
              'NPFormal.SupportedArcs.h04d_arc_minimum',
              'NPFormal.PairLocalBidirection.pair_local_minimum')
    receipt = current_focused_receipt(proof_path, proofs)
    if not rows or receipt is None:
        return []
    components = [dict(
        id='bidirected-hamiltonian-arc-support', evidence='kernel_checked_component',
        verification=proof_path, theorems=list(proofs), primitive_consumers=[row['id'] for row in rows],
        applicable_contracts=['strict_division'], strict_factor=2,
        lower_bounds={'same_label_subgraph': {'arcs': '2*m_H'}, 'pair_local_subgraph': {'arcs': '2*m'}},
        scope='Same-label arc-deletion targets of the bidirected source. On positive instances, strict integer '
              'recovery forces factor two and retains both arcs of each of the m_H edges on a Hamiltonian cycle. '
              'The union of these arcs attains the bound given a complete witness inventory. A pair-local '
              'rule correct on the complete input must retain all source arcs, giving the scoped 2*m minimum.',
        full_primitive_optimality=False, full_route_optimality=False,
        strict_division_helper_minimum_proved=False,
    )]

    triangle_proofs = (
        'NPFormal.PairLocalDecision.compiler_is_mask', 'NPFormal.PairLocalTriangle.correct_iff_shape',
        'NPFormal.PairLocalExact.correct_iff_unique', 'NPFormal.PairLocalExact.exactWitnesses',
        'NPFormal.PairLocalTriangle.exact_orders', 'NPFormal.PairLocalSizes.triangle_size',
        'NPFormal.PairLocalSizes.decision_size_covered', 'NPFormal.PairLocalSizes.exact_size_covered',
    )
    if set(triangle_proofs) <= receipt['audited_declarations'].keys():
        components.append(dict(
            id='pair-local-hamiltonian-triangle-frontier', evidence='kernel_checked_component',
            verification=proof_path, theorems=list(triangle_proofs), primitive_consumers=[],
            applicable_contracts=['decision', 'exact'],
            semantic_verification=True, exact_parameters_verified=True,
            lower_bounds={'decision_arcs': '2*m-max_T e(G[T])',
                          'exact_arcs_for_3_le_n_le_5': '2*m-max_T e(G[T])',
                          'exact_for_n_ge_6': 'infeasible'},
            scope='Simple undirected sources with n at least three. Keep source labels and delete arcs using '
                  'a rule local to each source adjacency bit. T ranges over labeled vertex triples. '
                  'A directed triangle attains the decision frontier and does so with exact parsimony '
                  'at orders three through five. Arbitrary same-label and relabeled reductions have separate scopes.',
            full_primitive_optimality=False, full_route_optimality=False,
            strict_division_helper_minimum_proved=False,
        ))
    degree_two_proofs = (
        'NPFormal.PairLocalExact.exactOnSource',
        'NPFormal.DegreeTwoHamiltonian.one_orientation',
        'NPFormal.DegreeTwoHamiltonian.parameters',
        'NPFormal.H07Frontend.anchor_minimum',
        'NPFormal.H07Frontend.key_order',
        'NPFormal.H07Frontend.compile',
        'NPFormal.H07Frontend.compact_size',
        'NPFormal.H07Frontend.compact_matches_extremes',
        'NPFormal.H07Frontend.witness_count',
        'NPFormal.DegreeTwoMinimum.arc_minimum',
        'NPFormal.DegreeTwoMinimum.strict_factor_and_size',
    )
    exact_rows = [
        row['id'] for row in data['implementations']
        if row.get('id') == 'H07' and row.get('function') == 'undirected_to_directed_bijective'
        and row.get('status') == 'tested' and row.get('counting') == 'bijective'
    ]
    if exact_rows and set(degree_two_proofs) <= receipt['audited_declarations'].keys():
        components.append(dict(
            id='hamiltonian-degree-two-anchor', evidence='kernel_checked_component',
            verification=proof_path, theorems=list(degree_two_proofs), primitive_consumers=exact_rows,
            applicable_contracts=['decision', 'exact', 'strict_division'],
            verified_branches={'n_lt_3_or_min_degree_lt_2': [0, 0],
                               'n_ge_3_and_min_degree_eq_2': ['n', '2*m-2']},
            lower_bounds={'positive_anchor_only_decision_arcs': '2*m-2',
                          'positive_anchor_only_exact_arcs': '2*m-2',
                          'positive_anchor_only_strict_division_arcs': '2*m'},
            strict_factor=2,
            scope='Simple undirected sources. H07 chooses the minimum-degree vertex, breaking ties by label. '
                  'The typed zero and degree-two branches preserve exact counts. Size minima at degree two '
                  'require a positive source, fixed labels, source-faithful targets and arc changes confined '
                  'to the chosen anchor. H07 attains the decision and exact minima. H04D attains strict recovery. '
                  'The high-degree selector uses a separate receipt.',
            full_primitive_optimality=False, full_route_optimality=False,
        ))
    fixed_neighborhood_proofs = (
        'NPFormal.DegreeThreeHamiltonian.ordered_orientations',
        'NPFormal.DegreeThreeHamiltonian.one_orientation',
        'NPFormal.DegreeThreeHamiltonian.witnesses',
        'NPFormal.H07Frontend.compile', 'NPFormal.H07Frontend.compact_three_size',
        'NPFormal.AnchorPairCounts.single_pair', 'NPFormal.AnchorPairCounts.transfer_count_contract',
        'NPFormal.AnchorPairCounts.decision_arc_minimum', 'NPFormal.AnchorPairCounts.exact_arc_minimum',
        'NPFormal.AnchorPairCounts.exact_degree_limit', 'NPFormal.AnchorPairCounts.strict_arc_minimum',
        'NPFormal.AnchorPairCounts.strict_bidirected', 'NPFormal.AnchorPairCounts.exact_codec',
        'NPFormal.AnchorPairCounts.extreme_representation', 'NPFormal.AnchorPairCounts.extreme_decision',
        'NPFormal.AnchorPairCounts.extreme_exact_three',
    )
    if exact_rows and set(fixed_neighborhood_proofs) <= receipt['audited_declarations'].keys():
        components.append(dict(
            id='hamiltonian-fixed-anchor-neighborhood', evidence='kernel_checked_component',
            verification=proof_path, theorems=list(fixed_neighborhood_proofs),
            primitive_consumers=exact_rows, applicable_contracts=['decision', 'exact', 'strict_division'],
            verified_branches={'n_ge_3_and_min_degree_eq_3': ['n', '2*m-2']},
            lower_bounds={'fixed_neighborhood_decision_arcs': '2*m-2',
                          'fixed_neighborhood_exact_arcs_for_degree_2_or_3': '2*m-2',
                          'fixed_neighborhood_exact_for_degree_ge_4': 'infeasible',
                          'fixed_neighborhood_strict_division_arcs': '2*m'},
            strict_factor=2,
            scope='Simple undirected sources, fixed vertex labels and a fixed anchor neighborhood of size d>=2. '
                  'An incident mask is held fixed across all graphs with that neighborhood. Every nonincident '
                  'edge is bidirected. Single-pair probes transfer ordinary count contracts to the two orientations '
                  'of each possible pair. H07 attains the exact size at degree three. Its guarded-port branch '
                  'at degree four and above uses a separate receipt.',
            full_primitive_optimality=False, full_route_optimality=False,
        ))
    selector_path = 'results/hamiltonian-guarded-row-lean.json'
    selector_proofs = (
        'NPFormal.SelectorRoster.pairTable_size',
        'NPFormal.SelectorRoster.emitFromSource_size',
        'NPFormal.SelectorRoster.rosterWitnesses',
        'NPFormal.SelectorBijection.targetWitnesses',
        'NPFormal.SelectorBijection.cycle_count',
        'NPFormal.SelectorSizes.emitter_size',
        'NPFormal.SelectorSizes.least_degree_minimum',
        'NPFormal.SelectorSizes.smaller_division',
        'NPFormal.CycleRooting.canonicalAtWitnesses',
        'NPFormal.H07Complete.target',
        'NPFormal.H07Complete.witnesses',
        'NPFormal.H07Complete.exact_count',
        'NPFormal.H07Selection.chosen_key',
        'NPFormal.H07Selection.selected_sizes',
        'NPFormal.H07Selection.selected_minimum',
    )
    if exact_rows and current_focused_receipt(selector_path, selector_proofs) is not None:
        components.append(dict(
            id='hamiltonian-guarded-selector-exact', evidence='kernel_checked_component',
            verification=selector_path, theorems=list(selector_proofs), primitive_consumers=exact_rows,
            applicable_contracts=['exact'],
            verified_branches={'n_ge_3_and_min_degree_ge_4': ['n+11*p', '2*(m-d)+24*p']},
            lower_bounds={'fixed_selector_over_anchors': ['n+11*p', '2*(m-d)+24*p']},
            scope='The typed H07 dispatcher emits the public rooted directed target from the source edge list. '
                  'Exact counts use the ordinary canonical undirected cycle relation, including the empty and '
                  'low-degree branches. For normalized simple source edges, the typed anchor minimizes degree '
                  'and breaks ties by label. The selected compact layout attains both size minima over anchors '
                  'of that fixed layout. Factor-two bidirection is strictly smaller in both dimensions on '
                  'the high-degree branch. Finite replay compares the selected anchor and complete graph '
                  'with Python, along with both directions of public witness normalization.',
            full_primitive_optimality=False, full_route_optimality=False,
        ))
    return components


def directed_hamiltonian_path_components(data):
    proof_path = 'results/hamiltonian-directed-paths-lean.json'
    proofs = (
        'NPFormal.DirectedCyclePaths.forced_endpoints',
        'NPFormal.DirectedCyclePaths.pathWitnesses',
        'NPFormal.FixedCyclePaths.witnesses',
        'NPFormal.SplitArcTape.graph_from_tape',
        'NPFormal.SplitArcTape.tape_length',
        'NPFormal.CycleSplitMask.output_unchanged',
        'NPFormal.H07DirectedPaths.exact_count',
        'NPFormal.H07DirectedPaths.high_size',
        'NPFormal.H07DirectedPaths.high_anchor_minimum',
    )
    receipt = current_focused_receipt(proof_path, proofs)
    suffixes = {'K25-dhc-dhp', 'K25-dhc-st'}
    admitted = {r['id'] for r in data['implementations']
                if r['id'] in suffixes and r.get('status') == 'tested' and r.get('counting') == 'bijective'}
    if receipt is None or admitted != suffixes:
        return []
    return [dict(
        id='hamiltonian-directed-split-paths', evidence='kernel_checked_component',
        verification=proof_path, theorems=list(proofs), primitive_consumers=sorted(admitted),
        exact_route_consumers=receipt['routes'], applicable_contracts=['decision', 'exact'],
        verified_branches={'directed_cycle_order_lt_2': [2, 0],
                           'directed_cycle_order_ge_2': ['n+1', 'm'],
                           'compact_h07_high_degree_prefix': ['n+11*p+1', '2*(m-d)+24*p']},
        lower_bounds={'fixed_label_uniform_masks': ['n+1', 'm'],
                      'compact_h07_selector_over_anchors_with_fixed_suffix': ['n+11*p+1', '2*(m-d)+24*p']},
        scope='Both path codecs have ordinary witness inverses, and the two H07 routes compose the same suffix. '
              'The suffix arc lower bound applies at each order to fixed split labels and one mask shared by '
              'all loopless directed inputs. Every feasible mask leaves the exact split adjacency. '
              'The high-degree route minimum ranges over anchor choices in the compact selector with this suffix.',
        full_primitive_optimality=False, full_route_optimality=False,
    )]

def hamiltonian_path_components(data):
    components = directed_hamiltonian_path_components(data)
    proof_path = 'results/hamiltonian-undirected-paths-lean.json'
    proofs = (
        'NPFormal.OneLeafCyclePath.witnesses',
        'NPFormal.DirectedUndirectedPaths.reduction',
        'NPFormal.DirectedUndirectedPaths.vertices',
        'NPFormal.OneLeafEdgeCounts.target_edges',
        'NPFormal.OneLeafEdgeCounts.small_size',
        'NPFormal.SpanningLongestPath.witnesses',
        'NPFormal.SpanningThresholdMinimum.threshold_forced',
        'NPFormal.H07UndirectedPaths.exact_count',
        'NPFormal.H07UndirectedPaths.high_size',
        'NPFormal.H07UndirectedPaths.high_anchor_minimum',
        'NPFormal.UniformLeafMinimum.positive_budget',
    )
    receipt = current_focused_receipt(proof_path, proofs)
    suffixes = [row['id'] for row in data['implementations']
                if row['id'] == 'K25-dhc-uhp' and row.get('status') == 'tested'
                and row.get('counting') == 'bijective']
    if receipt is not None and suffixes:
        components.append(dict(
            id='hamiltonian-undirected-one-leaf-paths', evidence='kernel_checked_component',
            verification=proof_path, theorems=list(proofs), primitive_consumers=suffixes,
            exact_route_consumers=receipt['routes'], applicable_contracts=['decision', 'exact'],
            verified_branches={'directed_cycle_order_lt_2': [2, 0],
                               'directed_cycle_order_ge_2': ['3*n+1', '2*n+m'],
                               'compact_h07_high_degree_prefix': ['3*n+33*p+1', '2*n+2*(m-d)+46*p'],
                               'longest_path_threshold': 'target_path_order'},
            lower_bounds={'uniform_root_seam_deletion': 'one designated pendant vertex and its edge',
                          'compact_h07_selector_over_anchors_with_one_leaf': [
                              '3*n+33*p+1', '2*n+2*(m-d)+46*p'],
                          'unchanged_graph_order_only_longest_path_threshold': 'target_path_order'},
            scope='The one-leaf suffix and both H07 compositions have ordinary witness inverses. '
                  'The intermediate graph sizes are proved and the graph and threshold are compared with '
                  'Python. The leaf lower bound ranges over fixed pendant-vertex budgets for the uniform '
                  'split-root seam template. The compact prefix and one-leaf suffix minimize both size '
                  'coordinates over the same compact layout with a different anchor. At order at least two the spanning threshold '
                  'is forced among order-only thresholds on the unchanged graph over all undirected inputs.',
            full_primitive_optimality=False, full_route_optimality=False,
        ))
    return components

def native_hamiltonian_path_components(data):
    proof_path = 'results/native-hamiltonian-paths-lean.json'
    proofs = (
        'NPFormal.RegisteredLongestPath.witnesses',
        'NPFormal.RegisteredLongestPath.parameters',
        'NPFormal.RegisteredLongestPath.positive_target_vertices',
        'NPFormal.RegisteredLongestPath.threshold_forced',
        'NPFormal.NativePathPrefix.witnesses',
        'NPFormal.NativePathPrefix.mask_factor_after_suffix',
        'NPFormal.NativePathRoutes.directedLongestWitnesses',
        'NPFormal.NativePathRoutes.undirectedPathWitnesses',
        'NPFormal.NativePathRoutes.fixedPathWitnesses',
        'NPFormal.NativePathRoutes.longestPathWitnesses',
        'NPFormal.NativePathRoutes.tspWitnesses',
        'NPFormal.NativePathRoutes.longestCycleWitnesses',
        'NPFormal.NativePathRouteSizes.directed_prefix',
        'NPFormal.NativePathRouteSizes.undirected_prefix',
        'NPFormal.NativePathRouteSizes.fixed_path_arcs',
        'NPFormal.NativePathRouteSizes.directed_outputs_dominance',
        'NPFormal.NativePathRouteSizes.undirected_outputs_dominance',
        'NPFormal.NativePathRouteSizes.tsp_format_minimum',
        'NPFormal.NativePathEndpointFrontier.equal_count_iff_admits_all',
        'NPFormal.NativePathEndpointFrontier.directedWitnesses',
        'NPFormal.NativePathEndpointFrontier.undirectedWitnesses',
        'NPFormal.NativePathEndpointFrontier.directed_minimum',
        'NPFormal.NativePathEndpointFrontier.undirected_minimum',
    )
    receipt = current_focused_receipt(proof_path, proofs)
    if receipt is None or receipt['replay'].get('registered_attachment') != 'endpoint_sensitive':
        return []
    consumers = {'LW01-longest-path': 'hamiltonian_to_longest_walk',
                 'RB01-dhp': 'path_to_cycle', 'RB01-uhp': 'path_to_cycle'}
    primitive = [row['id'] for row in data['implementations']
                 if consumers.get(row['id']) == row['function']
                 and row['status'] == 'tested' and row['counting'] == 'bijective'
                 and (row['function'] != 'path_to_cycle' or row.get('options', {}).get('endpoint_sensitive'))]
    if set(primitive) != consumers.keys():
        return []
    return [dict(
        id='native-hamiltonian-paths', evidence='kernel_checked_component',
        verification=proof_path, theorems=list(proofs), primitive_consumers=primitive,
        exact_route_consumers=receipt['routes'], applicable_contracts=['decision', 'exact'],
        verified_branches={
            'empty_undirected_path': [1, 0, 1],
            'nonempty_undirected_path': ['n', 'm', 'n'],
            'fixed_endpoint_split': ['N+1', 'M', 0, 'N'],
        },
        lower_bounds={
            'positive_longest_path_target_vertices': 1,
            'unchanged_graph_order_only_threshold_order_ge_2': 'n',
            'unsigned_complete_tsp_with_retained_cycle_labels': ['N', 'P', 1, 1, 'P+1'],
            'fixed_graph_one_root_directed_exact': 'm+|support(start)|+|support(end)|',
            'fixed_graph_one_root_undirected_exact': 'm+|support(start) union support(end)|',
        },
        strict_division_excluded_for_attachment_masks_with_exact_suffix=True,
        scope='The six listed native routes preserve exact counts with the registered endpoint-sensitive '
              'attachment. The universal reference preserves the same counts. The endpoint selector preserves the order '
              'and propagates savings through the fixed graph suffixes. The longest-path threshold bound '
              'keeps the graph unchanged and requires correctness on every graph of the given order. '
              'The TSP format bound retains the prefix vertices and assumes complete unsigned fields. '
              'The per-instance root-mask optimum is attained from a supplied complete source witness enumeration.',
        full_primitive_optimality=False, full_route_optimality=False,
    )]


def hamiltonian_cycle_destination_components(data):
    proof_path = 'results/hamiltonian-cycle-destinations-lean.json'
    proofs = (
        'NPFormal.SpanningLongestCycle.around_iff',
        'NPFormal.SpanningLongestCycle.witnesses',
        'NPFormal.CycleThresholdMinimum.threshold_forced',
        'NPFormal.SplitCycleDestinations.tsp_count',
        'NPFormal.SplitCycleDestinations.longest_count',
        'NPFormal.SplitCycleDestinations.zero_one_parameters',
        'NPFormal.SplitCycleDestinations.metric_parameters',
        'NPFormal.SplitCycleDestinations.longest_order',
        'NPFormal.SplitCycleDestinations.longest_edges',
        'NPFormal.SplitCycleDestinations.zero_one_minimum',
        'NPFormal.SplitCycleDestinations.metric_minimum',
        'NPFormal.SplitCycleDestinations.longest_minimum',
    )
    receipt = current_focused_receipt(proof_path, proofs)
    if receipt is None:
        return []
    primitive = [row['id'] for row in data['implementations']
                 if row['id'] == 'LW01-longest-cycle' and row.get('status') == 'tested'
                 and row.get('counting') == 'bijective']
    if not primitive:
        return []
    return [dict(
        id='hamiltonian-cycle-destinations', evidence='kernel_checked_component',
        verification=proof_path, theorems=list(proofs), primitive_consumers=primitive,
        exact_route_consumers=receipt['routes'], applicable_contracts=['decision', 'exact'],
        verified_branches={
            'longest_cycle_order_lt_2': [0,0,0],
            'split_to_longest_cycle_order_ge_2': ['3*n','2*n+m','3*n'],
            'split_to_zero_one_tsp': ['N','P',1,0,1,'P+1'],
            'split_to_positive_metric_tsp': ['N','P',2,'N','b','2*P+b'],
        },
        lower_bounds={
            'uniform_split_then_spanning_longest_cycle': ['3*n','2*n+m','3*n'],
            'same_graph_order_only_cycle_threshold_order_ge_4': 'order',
            'uniform_split_then_unsigned_complete_tsp': ['N','P',1,1,'P+1'],
            'uniform_split_then_positive_two_cost_tsp': ['N','P',2,'b','2*P+b'],
        },
        scope='The H02 routes to both TSP cost formats and to longest cycle preserve exact counts. '
              'Split size minima compare uniform two-port templates with the same crossing wiring. '
              'The TSP minima also require split-vertex retention and complete positive-width unsigned '
              'fields. The positive metric comparison adds a nominal bad cost of at least two and a '
              'budget at least the target order. At orders at least four, preserving feasibility on '
              'all undirected graphs forces the order-only threshold for an unchanged graph.',
        full_primitive_optimality=False, full_route_optimality=False,
    )]


def fixed_hamiltonian_path_cycle_components(data):
    proof_path = 'results/fixed-hamiltonian-path-cycle-lean.json'
    proofs = (
        'NPFormal.FixedPathCycle.count_eq',
        'NPFormal.FixedPathCycle.vertices',
        'NPFormal.FixedPathArcFrontier.arc_count',
        'NPFormal.FixedPathArcFrontier.arc_minimum',
        'NPFormal.FixedPathArcMinimum.retained_forced',
        'NPFormal.FixedPathRoutes.cycleWitnesses',
        'NPFormal.FixedPathRoutes.tspWitnesses',
        'NPFormal.FixedPathRoutes.directedPathWitnesses',
        'NPFormal.FixedPathRoutes.undirectedPathWitnesses',
        'NPFormal.FixedPathRoutes.longestPathWitnesses',
        'NPFormal.FixedPathRoutes.longestCycleWitnesses',
    )
    receipt = current_focused_receipt(proof_path, proofs)
    if receipt is None or not receipt['replay']['registered_drops_direct']:
        return []
    primitive = [row['id'] for row in data['implementations']
                 if row['id'] == 'K25-st-dhc' and row.get('function') == 'st_path_to_cycle'
                 and row.get('status') == 'tested' and row.get('counting') == 'bijective']
    if not primitive:
        return []
    return [dict(
        id='fixed-hamiltonian-path-cycle', evidence='kernel_checked_component',
        verification=proof_path, theorems=list(proofs), primitive_consumers=primitive,
        exact_route_consumers=receipt['routes'], applicable_contracts=['decision', 'exact'],
        verified_branches={
            'equal_endpoints_order_gt_1': [0, 0],
            'singleton': [2, 2],
            'distinct_endpoints': ['n+1', 'm-outdegree(t)-indegree(s)+[t->s]-[n>2 and s->t]+2'],
        },
        lower_bounds={'uniform_fixed_label_arc_mask': ['n+1', '2+number_of_retained_old_arcs']},
        scope='Fix the original labels and the two attachments of the fresh vertex. Over all simple '
              'digraphs of a given order and fixed distinct endpoints, even decision completeness '
              'forces a uniform old-arc mask to keep every arc that the registered construction keeps. '
              'This lower bound also applies to known positive-factor count recovery in the same class. '
              'The six listed compositions have exact witness equivalences.',
        full_primitive_optimality=False, full_route_optimality=False,
    )]


def graph_deletion_components(data):
    from np.research.graph_deletion import verify_mixed_numeric as mixed_numeric

    """Admit focused graph-deletion proofs independently of the canonical receipt."""
    cnf_rows = [
        row for row in data['implementations']
        if row.get('function') == 'deletion_to_cnf' and row.get('status') == 'tested'
    ]
    cnf_consumers = tuple(sorted(row['id'] for row in cnf_rows))
    fan_sources = {'feedback-vertex-set', 'odd-cycle-transversal'}
    guarded_sources = fan_sources | {'directed-feedback-arc-set'}
    guarded_consumers = tuple(sorted(row['id'] for row in cnf_rows if row['source'] in guarded_sources))
    guarded_fan_consumers = tuple(sorted(row['id'] for row in cnf_rows if row['source'] in fan_sources))
    guarded_port_consumers = tuple(sorted(
        row['id'] for row in cnf_rows if row['source'] == 'directed-feedback-arc-set'
    ))
    auto_budget_consumers = tuple(sorted(
        row['id'] for row in cnf_rows
        if row.get('options', {}).get('cardinality_encoding', 'auto') in ('auto', 'direct')
    ))
    auto_graph_consumers = tuple(sorted(
        row['id'] for row in cnf_rows
        if row.get('options', {}).get('graph_encoding', 'auto') == 'auto'
    ))
    narrow_consumers = tuple(sorted(row['id'] for row in cnf_rows if row['target'] == '3sat'))
    specifications = (
        (
            'one-copy-fan-decision',
            'results/graph-deletion-fan-decision-lean.json',
            ('NPFormal.DeletionSatFanDecision.decode_encode',
             'NPFormal.DeletionSatFanDecision.signed_count_law',
             'NPFormal.DeletionSatDecision.positive_bundle_minimum'),
            ('GD02D-feedback-vertex-set', 'GD02D-odd-cycle-transversal'),
            ('decision',),
            'Simultaneous vertex and edge minima on the fixed base with positive fan widths. '
            'The signed witness section and rational count law are checked for both predicates.',
        ),
        (
            'directed-arc-deletion-connectors',
            'results/graph-deletion-arc-division-production.json',
            ('NPFormal.DeletionSatDivision.count_law',
             'NPFormal.DeletionSatDivisionRoute.recover_count',
             'NPFormal.DeletionSatPortOptimum.minimum'),
            ('GD02-directed-feedback-arc-set', 'GD02F-directed-feedback-arc-set'),
            ('exact', 'strict_division'),
            'Fixed base and positive symmetric connector widths. The exact layout minimizes vertices '
            'and arcs for satisfiable sources. The one-copy layout has a checked tagged count and size law.',
        ),
        (
            'graph-only-cover-view-transport',
            'results/graph-deletion-graph-views-lean.json',
            ('NPFormal.DeletionProductionViews.fanAccepts',
             'NPFormal.DeletionProductionViews.portWitnesses',
             'NPFormal.DeletionBidirectedView.witnesses'),
            cnf_consumers,
            ('exact',),
            'Accepted bidirected, triangle-fan and port certificates preserve the full raw witness '
            'inventory, including slack choices. Applies to the graph-only cover view before CNF emission.',
        ),
        (
            'tight-cover-cnf-dispatch',
            'results/graph-deletion-cover-dispatch-lean.json',
            ('NPFormal.DeletionCoverDispatch.parsedFan',
             'NPFormal.DeletionCoverDispatch.parsedPorts',
             'NPFormal.DeletionCoverDispatch.certifiedPorts',
             'NPFormal.DeletionCoverDispatch.bidirected',
             'NPFormal.DeletionCoverDispatch.flat_count',
             'NPFormal.DeletionCoverDispatch.narrow_count'),
            cnf_consumers,
            ('exact',),
            'At a checked positive tight clique budget, table recognition chooses between the '
            'compact table and ordinary block layouts. Both emitted widths have exact raw witness codecs.',
        ),
        (
            'tight-cover-table-variable-minima',
            'results/graph-deletion-cover-dispatch-lean.json',
            ('NPFormal.DeletionTableOptimum.exact_dense_variables',
             'NPFormal.DeletionTableOptimum.strict_dense_variables',
             'NPFormal.DeletionTableOptimum.complete_output',
             'NPFormal.DeletionTableOptimum.doubleTag',
             'NPFormal.DeletionTableOptimum.constant_decision'),
            cnf_consumers,
            ('decision', 'exact', 'strict_division'),
            'A P-bit table output with more than 2^(P-1) models attains the exact variable minimum. '
            'Every strict uniform competitor needs at least P+1 bits. For complete tables the '
            'exact, factor-two and decision forms attain all four size coordinates.',
        ),
        (
            'slack-cover-cnf-dispatch',
            'results/graph-deletion-slack-cnf-lean.json',
            ('NPFormal.DeletionSlackCNF.compile',
             'NPFormal.DeletionSlackCNF.parsedFan',
             'NPFormal.DeletionSlackCNF.certifiedPorts',
             'NPFormal.DeletionSlackCNF.bidirected',
             'NPFormal.DeletionSlackCNF.narrowLayout'),
            cnf_consumers,
            ('exact',),
            'Checked slack cover views retain every raw mask slot and use exact direct, unary or '
            'binary budget codecs for both widths. Replay supplies the effective Python recipe.',
        ),
        (
            'vacuous-cover-fixed-mask-minima',
            'results/graph-deletion-slack-cnf-lean.json',
            ('NPFormal.DeletionSlackOptimum.vacuous_output',
             'NPFormal.DeletionSlackOptimum.vacuous_lengths',
             'NPFormal.DeletionSlackOptimum.fixed_mask_minimum'),
            cnf_consumers,
            ('exact',),
            'When the budget admits every raw mask, distinct ordered base edges with injective slot '
            'labels give simultaneous clause, literal and width minima over CNFs on the same '
            'mask coordinates with pointwise identical acceptance.',
        ),
        (
            'constant-deletion-cnf-minima',
            'results/graph-deletion-constant-cnf-lean.json',
            ('NPFormal.DeletionConstantCNF.negative',
             'NPFormal.DeletionConstantCNF.emptySlots',
             'NPFormal.DeletionConstantCNF.zero',
             'NPFormal.DeletionConstantCNF.parsedFan',
             'NPFormal.DeletionConstantCNF.certifiedPorts',
             'NPFormal.DeletionConstantCNF.reciprocal',
             'NPFormal.DeletionConstantCNF.accepted_size',
             'NPFormal.DeletionConstantCNF.rejected_size',
             'NPFormal.DeletionConstantCNF.rejected_rows_minimum'),
            cnf_consumers,
            ('decision', 'exact'),
            'Zero-variable SAT and 3SAT outputs attain (0,0,0,0) for the unique empty-cut '
            'witness and (0,1,0,0) for infeasibility. Covers signed negative budgets, '
            'feasible empty slots, zero budgets with a reflected graph verdict, and positive '
            'budgets below a checked clique floor. The Python graph verdict is replayed.',
        ),
        (
            'deletion-fallback-dispatch',
            'results/graph-deletion-fallback-cnf-lean.json',
            ('NPFormal.DeletionFallbackCNF.compile',
             'NPFormal.DeletionFallbackCNF.reach_valid',
             'NPFormal.DeletionFallbackCNF.no_cut_iff',
             'NPFormal.DeletionFallbackCNF.cycleCandidate',
             'NPFormal.DeletionFallbackCNF.reach_small',
             'NPFormal.DeletionFallbackCNF.cycles_small',
             'NPFormal.DeletionFallbackSelector.graph_exhausted'),
            cnf_consumers,
            ('exact',),
            'Typed SAT and 3SAT outputs after the constant and cover preflight. Normalized graphs '
            'use the reflected no-cut verdict, a complete bounded cycle tape, or reachability. '
            'Both recipes share the raw deletion witness inventory.',
        ),
        (
            'deletion-signed-dispatch',
            'results/graph-deletion-signed-dispatch-lean.json',
            ('NPFormal.DeletionSignedCNF.compile',
             'NPFormal.DeletionSignedCNF.naturalize',
             'NPFormal.DeletionSignedCNF.empty_hits',
             'NPFormal.DeletionSignedCNF.coverDispatch',
             'NPFormal.DeletionSignedCNF.reciprocal_recognizes',
             'NPFormal.DeletionCoverSlots.tight',
             'NPFormal.DeletionCoverSlots.restore_saturated',
             'NPFormal.DeletionSignedCoverInputs.ports',
             'NPFormal.DeletionSignedCoverInputs.oddFan',
             'NPFormal.DeletionSignedForestInput.forestFan'),
            cnf_consumers,
            ('exact',),
            'One typed signed-budget dispatcher for normalized graphs and both SAT widths. Constant, '
            'checked-cover and fallback branches preserve ordinary witness counts. Accepted certificates '
            'supply reciprocal, fan and port cover views. At a tight floor, a saturated injection '
            'restores every omitted raw slot to false. Python output and witness maps are replayed.',
        ),
        (
            'deletion-raw-cover-discovery',
            'results/graph-deletion-discovered-views-lean.json',
            ('NPFormal.DeletionGreedyCliques.fits_by_mask',
             'NPFormal.DeletionGreedyCliques.first_compatible',
             'NPFormal.DeletionGreedyCliques.partition_perm',
             'NPFormal.DeletionGreedyCliques.owner_cliques',
             'NPFormal.DeletionDiscoveredViews.checked_first_fit',
             'NPFormal.DeletionDiscoveredViews.reciprocal_recognizes',
             'NPFormal.DeletionDiscoveredViews.forest_recognizes',
             'NPFormal.DeletionDiscoveredViews.odd_recognizes',
             'NPFormal.DeletionDiscoveredViews.ports_recognizes',
             'NPFormal.DeletionDiscoveredViews.compile'),
            cnf_consumers,
            ('exact',),
            'The Lean compiler computes its own raw graph cover view and first-fit clique '
            'partition for all four deletion problems and both SAT widths. The Boolean '
            'membership test agrees with the bitmask subset test. Every returned view '
            'has a checked raw witness bijection. Python discovery and the resulting '
            'CNF are compared on the replay cases.',
        ),
        (
            'deletion-bitmap-clique-refinement',
            'results/graph-deletion-bitmap-cliques-lean.json',
            ('NPFormal.DeletionBitmapCliques.insert_agrees',
             'NPFormal.DeletionBitmapCliques.scan_agrees',
             'NPFormal.DeletionBitmapCliques.partition_agrees',
             'NPFormal.DeletionBitmapCliques.containing_agrees',
             'NPFormal.DeletionBitmapCheck.checker_iff',
             'NPFormal.DeletionBitmapCheck.partition_valid',
             'NPFormal.DeletionBitmapCheck.checked_agrees'),
            cnf_consumers,
            ('exact',),
            'The nonnegative bitmask first-fit scan yields the same ordered blocks as '
            'the certified list partition. The executable guard is equivalent to exact '
            'coverage by disjoint nonempty clique blocks with no high bits. A generated '
            'partition always passes, and its per-vertex words agree with the typed '
            'block owners. The replay compares both outputs with Python.',
        ),
        (
            'deletion-packed-protection-guard',
            'results/graph-deletion-bitmap-cover-guard-lean.json',
            ('NPFormal.DeletionBitmapProtection.group_bit',
             'NPFormal.DeletionBitmapProtection.protected_check_iff',
             'NPFormal.DeletionBitmapCoverGuard.minimum_bound',
             'NPFormal.DeletionBitmapCoverGuard.check_agrees',
             'NPFormal.DeletionBitmapCoverGuard.certifies',
             'NPFormal.DeletionCoverWidthMinimum.least_widths'),
            guarded_consumers,
            ('exact',),
            'On a fixed nonempty base, the packed neighbor tests and minimum-width '
            'branches agree with the typed cover guard. With the first-fit partition '
            'fixed, guard acceptance is exactly the componentwise lower bound on '
            'bundle widths. The replay checks Python guard decisions and attained widths.',
        ),
        (
            'deletion-guard-fan-size-minimum',
            'results/graph-deletion-bitmap-cover-guard-lean.json',
            ('NPFormal.DeletionCoverWidthMinimum.cheapest_passes',
             'NPFormal.DeletionCoverWidthMinimum.minimum_copies',
             'NPFormal.DeletionCoverWidthMinimum.emitted_minimum',
             'NPFormal.DeletionCoverWidthMinimum.cheapest_exact'),
            guarded_fan_consumers,
            ('exact',),
            'The least widths attain simultaneous emitted vertex and edge minima '
            'over undirected fan layouts with the same base and first-fit partition '
            'that pass the protected-cover guard at this budget. The minimized '
            'layout inherits the exact core and optional-deletion witness condition.',
        ),
        (
            'deletion-guarded-port-size-minimum',
            'results/graph-deletion-guarded-port-minimum-lean.json',
            ('NPFormal.DeletionGuardedPortMinimum.direction_minima',
             'NPFormal.DeletionGuardedPortMinimum.cheapest_passes',
             'NPFormal.DeletionGuardedPortMinimum.cheapest_sizes',
             'NPFormal.DeletionGuardedPortMinimum.emitted_minimum',
             'NPFormal.DeletionGuardedPortMinimum.labeled_minimum',
             'NPFormal.DeletionGuardedPortMinimum.cheapest_witnesses',
             'NPFormal.DeletionGuardedPortMinimum.tight_witnesses'),
            guarded_port_consumers,
            ('exact',),
            'With a fixed nonempty labeled base and first-fit partition, the direct arc '
            'and least required private detours in each direction minimize both emitted '
            'sizes among port layouts passing the guard. Checked raw realizations have '
            'the same minima. The exact codec retains optional cuts at general budgets '
            'and restricts to minimum core covers at the clique floor.',
        ),
        (
            'deletion-guarded-port-emission',
            'results/graph-deletion-port-emission-lean.json',
            ('NPFormal.DeletionPortEmission.shape',
             'NPFormal.DeletionPortEmission.raw_simple',
             'NPFormal.DeletionPortEmission.raw_loopless',
             'NPFormal.DeletionPortEmission.minimizer_sizes',
             'NPFormal.DeletionPortEmission.minimizer_attained',
             'NPFormal.DeletionPortEmission.tight_witnesses'),
            guarded_port_consumers,
            ('exact',),
            'The finite port inventories construct their own certified labels and raw arc '
            'tape. On an ordered simple base the tape gives a simple loopless graph. '
            'The emitted minimum is attained at the previously proved size vector '
            'and has exact tight-budget witness inverses. The Python comparison '
            'accounts for normalization of arc order.',
        ),
        (
            'deletion-normalized-port-cnf',
            'results/graph-deletion-normalized-port-cnf-lean.json',
            ('NPFormal.DeletionPortNormalization.canonical',
             'NPFormal.DeletionPortNormalization.shape',
             'NPFormal.DeletionPortNormalization.witnesses',
             'NPFormal.DeletionPortNormalization.witness_slot',
             'NPFormal.DeletionNormalizedPortCNF.emitted_size',
             'NPFormal.DeletionNormalizedPortCNF.compile',
             'NPFormal.DeletionNormalizedPortCNF.tightWitnesses'),
            guarded_port_consumers,
            ('exact',),
            'Lexicographic arc normalization preserves the size and exactly reindexes '
            'the raw deletion witnesses. The producer can supply the normalized '
            'guarded view to the signed port compiler at either SAT width. At '
            'the clique floor the composed codec starts with minimum core covers. '
            'The replay compares sorted slots and both signed CNF widths with Python.',
        ),
        (
            'deletion-port-recognition',
            'results/graph-deletion-port-recognition-lean.json',
            ('NPFormal.DeletionPortSeeds.distinct_ports',
             'NPFormal.DeletionPortSeeds.seed_scan',
             'NPFormal.DeletionPortSeeds.pairs_from_seeds',
             'NPFormal.DeletionPortSeeds.pairs_perm',
             'NPFormal.DeletionPortRecognition.base_iff',
             'NPFormal.DeletionPortRecognition.check_shape_iff',
             'NPFormal.DeletionPortRecognition.arc_name_found',
             'NPFormal.DeletionPortRecognition.guard_iff',
             'NPFormal.DeletionPortRecognition.recognizes_iff'),
            guarded_port_consumers,
            ('exact',),
            'On raw directed graphs the seed scan is equivalent to a simultaneous '
            'exit test and recovered pairs are invariant under arc permutations. '
            'Discovery accepts precisely when its reconstructed candidate has a '
            'live positive budget, certified vertex and arc labels, and directional '
            'widths satisfying the first-fit guard. Accepted arc names resolve to '
            'their raw positions. Python discovery is compared on replay fixtures.',
        ),
        (
            'deletion-port-scan-conditions',
            'results/graph-deletion-port-scan-conditions-lean.json',
            ('NPFormal.DeletionPortShapeInventory.parser_matches_iff',
             'NPFormal.DeletionPortShapeInventory.link_iff',
             'NPFormal.DeletionPortScanConditions.unique_ports',
             'NPFormal.DeletionPortScanConditions.unused_path',
             'NPFormal.DeletionPortScanConditions.direct_to_entry',
             'NPFormal.DeletionPortScanConditions.detour_tape',
             'NPFormal.DeletionPortScanConditions.width_count',
             'NPFormal.DeletionPortScanConditions.widths_reciprocal',
             'NPFormal.DeletionPortScanConditions.local_checks'),
            guarded_port_consumers,
            ('exact',),
            'For a simple raw directed tape, the parser shape certificate is equivalent '
            'to the directed inventory test on the same candidate. Certified labels '
            'force the singleton-neighbor and endpoint-role tests. The vertex-order '
            'scan gives the exact detour list and directional count, and admitted '
            'widths force a reverse connector. Whole scan output is compared with '
            'the Python reconstruction on replay inputs.',
        ),
        (
            'deletion-port-whole-scan',
            'results/graph-deletion-port-whole-scan-lean.json',
            ('NPFormal.DeletionPortWholeScan.scan_vertices',
             'NPFormal.DeletionPortWholeScan.scan_arcs',
             'NPFormal.DeletionPortWholeScan.scan_inventories',
             'NPFormal.DeletionPortWholeScanConverse.shape_from_scan',
             'NPFormal.DeletionPortWholeScanConverse.shape_iff_scan',
             'NPFormal.DeletionPortWholeScanConverse.recognizes_iff_scan',
             'NPFormal.DeletionPortWholeScanCheck.role_check_iff',
             'NPFormal.DeletionPortWholeScanCheck.inventory_check_iff',
             'NPFormal.DeletionPortWholeScanCheck.scan_check_agrees'),
            guarded_port_consumers,
            ('exact',),
            'The ordered directed scan model emits the complete vertex and arc '
            'inventories without duplicates on a certified simple tape. Conversely '
            'valid scan roles and a complete inventory reconstruct the typed slot '
            'certificate. The Boolean shape checks agree for any nonempty simple '
            'raw tape. The ordered output is compared with Python in replay.',
        ),
        (
            'deletion-port-returned-view',
            'results/graph-deletion-port-returned-view-lean.json',
            ('NPFormal.DeletionPortEvents.index_iff',
             'NPFormal.DeletionPortEvents.observed_count',
             'NPFormal.DeletionPortEvents.width_agrees',
             'NPFormal.DeletionPortBundles.observed_edges_eq',
             'NPFormal.DeletionPortBundles.observed_bundles_eq',
             'NPFormal.DeletionPortBundles.guard_agrees',
             'NPFormal.DeletionPortBundles.returned_fields',
             'NPFormal.DeletionPortReturnedView.result_check_iff',
             'NPFormal.DeletionPortReturnedView.observed_view_agrees'),
            guarded_port_consumers,
            ('exact',),
            'A detour or direct arc contributes one count event to its ordered key. '
            'The event counts agree with the typed widths, and reciprocal counts '
            'give the same sorted bundles and guard input. On clean raw directed '
            'graphs the model agrees with discovery on both rejection and exact '
            'returned coordinates. Replay captures the actual Python guard arguments '
            'and exhaustively checks the raw witnesses of the returned fixture views.',
        ),
        (
            'deletion-fan-scan-inventory',
            'results/graph-deletion-fan-scan-lean.json',
            ('NPFormal.DeletionFanScan.assigned_iff',
             'NPFormal.DeletionFanScanShape.names_injective',
             'NPFormal.DeletionFanScanShape.shape_iff',
             'NPFormal.DeletionFanScanShape.scan_check_iff',
             'NPFormal.DeletionFanScanInventory.inventories_iff',
             'NPFormal.DeletionFanScanInventory.raw_sizes',
             'NPFormal.DeletionFanScanGuard.result_check_agrees',
             'NPFormal.DeletionFanScanGuard.scanWitnesses'),
            guarded_fan_consumers,
            ('exact',),
            'On loopless undirected tapes, the two-neighbor assignment test '
            'is equivalent to the typed shape check. On normalized simple '
            'tapes, canonical emission accounts for every vertex and edge '
            'exactly once and gives the raw size identities. The scan and '
            'bitmap guard produce the existing witness equivalence on all '
            'raw slots. Replay compares the ordered Python inventories, '
            'guard arguments, returned view fields and raw witnesses.',
        ),
        (
            'deletion-ordered-fan-dispatch',
            'results/graph-deletion-ordered-fan-dispatch-lean.json',
            ('NPFormal.DeletionFanScanOrder.observed_base_eq',
             'NPFormal.DeletionFanScanOrder.core_rank',
             'NPFormal.DeletionFanScanOrder.observed_group_eq',
             'NPFormal.DeletionFanScanOrder.observed_bundles_eq',
             'NPFormal.DeletionFanOrderedTapes.observed_satellites_eq',
             'NPFormal.DeletionFanOrderedTapes.observed_vertex_tape_eq',
             'NPFormal.DeletionFanOrderedTapes.observed_edge_tape_eq',
             'NPFormal.DeletionFanScanDispatch.observed_view_agrees',
             'NPFormal.DeletionFanScanDispatch.compile_agrees'),
            guarded_fan_consumers,
            ('exact',),
            'On sorted and endpoint-normalized undirected tapes, the raw '
            'base filter, vertex-order groups and ranked width list recover '
            'the same ordered tapes and optional view as the typed layout. '
            'Substituting the scan preserves the full signed compiler selection '
            'and both witness maps for every request and SAT width. Replay '
            'checks the actual Python guard arguments and emitted CNF.',
        ),
        (
            'deletion-mask-cover-no-cut',
            'results/graph-deletion-mask-cover-dispatch-lean.json',
            ('NPFormal.DeletionMaskCoverDispatch.mask_relation',
             'NPFormal.DeletionMaskCoverDispatch.no_cut_eq_empty',
             'NPFormal.DeletionMaskCoverDispatch.compile_known_eq',
             'NPFormal.DeletionMaskCoverDispatch.compile_agrees',
             'NPFormal.DeletionDiscoveredMaskCover.keeps_masks',
             'NPFormal.DeletionDiscoveredMaskCover.verdict_from_view',
             'NPFormal.DeletionDiscoveredMaskCover.compile_agrees'),
            cnf_consumers,
            ('exact',),
            'Every discovered cover in the four deletion modes preserves '
            'the raw mask. With a certified view the no-cut verdict is '
            'the emptiness of its base-edge list. The executable shortcut '
            'preserves the full signed compiler selection for every request '
            'and SAT width, with exact clauses and both witness maps.',
        ),
        (
            'deletion-direct-no-cut',
            'results/graph-deletion-direct-no-cut-lean.json',
            ('NPFormal.DeletionNoCutBits.seed_iff',
             'NPFormal.DeletionNoCutBits.pivot_iff',
             'NPFormal.DeletionNoCutReach.directed_iff',
             'NPFormal.DeletionNoCutReach.odd_iff',
             'NPFormal.DeletionNoCutForest.forest_iff',
             'NPFormal.DeletionDirectNoCut.check_iff',
             'NPFormal.DeletionDirectNoCut.check_eq',
             'NPFormal.DeletionDirectNoCut.selection_eq'),
            cnf_consumers,
            ('exact',),
            'Graph checks for the empty mask give the same no-cut verdict '
            'as the reachability circuit on clean tapes in all four deletion '
            'modes. Replacing the preflight preserves the complete signed '
            'selection, including clauses and both witness maps, for every '
            'recipe request and output width.',
        ),
        (
            'deletion-measured-recipe-selection',
            'results/graph-deletion-measured-fallback-lean.json',
            (
                'NPFormal.DeletionProgramScore.block_widths',
                'NPFormal.DeletionProgramScore.script_score',
                'NPFormal.DeletionProgramScore.choose_budget_eq',
                'NPFormal.DeletionBareCycleScore.prefix_score',
                'NPFormal.DeletionBareCycleScore.budget_rows_eq',
                'NPFormal.DeletionBareCycleScore.bare_measure_eq',
                'NPFormal.DeletionMeasuredChoice.select_agrees',
                'NPFormal.DeletionMeasuredChoice.minimum',
                'NPFormal.DeletionMeasuredFallback.compile_agrees',
                'NPFormal.DeletionMeasuredSigned.compile_agrees',
            ),
            cnf_consumers,
            ('exact',),
            'Exact scores for guarded programs and fresh-prefix cycle rows '
            'give the same literal-first minimum within the automatic '
            'recipe menu. The signed Lean compiler preserves the selected '
            'branch, ordered clauses and both witness maps on every clean input.',
        ),
        (
            'deletion-budget-score-minimum',
            'results/graph-deletion-fallback-cnf-lean.json',
            ('NPFormal.DeletionBudgetSelection.binomial_entry',
             'NPFormal.DeletionBudgetSelection.direct_allowed_iff',
             'NPFormal.DeletionBudgetSelection.automatic_minimum'),
            auto_budget_consumers,
            ('exact',),
            'Lexicographic (L,n,m,k) minimum over standalone exact budget tapes with one reserved '
            'false bit at the chosen width. Direct subset rows enter the comparison only when '
            'their binomial count meets the cutoff. Forced direct requests use the same '
            'comparison when the cutoff excludes direct enumeration.',
        ),
        (
            'deletion-graph-score-minimum',
            'results/graph-deletion-fallback-cnf-lean.json',
            ('NPFormal.DeletionFallbackSelector.graph_auto_minimum',
             'NPFormal.DeletionFallbackSelector.graph_auto_tie'),
            auto_graph_consumers,
            ('exact',),
            'The public automatic graph setting attains the lexicographic (L,n,m,k) minimum '
            'over the completed-cycle and reachability CNFs at the fixed effective budget '
            'recipe and width. A tie selects cycles.',
        ),
        (
            'deletion-numeric-route-frontier',
            ('results/graph-deletion-numeric-routes-lean.json',
             'results/graph-deletion-numeric-route-proofs.json'),
            ('NPFormal.FiniteRouteFrontier.after_nondominated',
             'NPFormal.FiniteRouteFrontier.after_covers',
             'NPFormal.DeletionFallbackRoutes.extend',
             'NPFormal.DeletionFallbackRoutes.best_nondominated',
             'NPFormal.DeletionFallbackRoutes.best_covers',
             'NPFormal.DeletionFallbackRoutes.memoized_sum_eq',
             'NPFormal.MemoizedPartition.output_eq',
             'NPFormal.DeletionFallbackRoutes.subsetSum',
             'NPFormal.DeletionFallbackRoutes.knapsack',
             'NPFormal.DeletionFallbackRoutes.partition'),
            narrow_consumers,
            ('exact',),
            'After the constant and cover preflight, compare all eight budget/graph request pairs '
            'through the typed 3SAT stage and the fixed exact suffix for Subset Sum, Knapsack or '
            'Partition. The frontier retains every nondominated final item-count and declared '
            'field-width vector, including ties. Each omitted candidate has a surviving '
            'componentwise bound. Both Lean witness maps compose on the typed intermediate '
            'instances.',
        ),
        (
            'deletion-signed-numeric-frontier',
            'results/graph-deletion-signed-routes-lean.json',
            ('NPFormal.DeletionSignedRoutes.evaluate',
             'NPFormal.DeletionSignedRoutes.request_count',
             'NPFormal.DeletionSignedRoutes.request_member',
             'NPFormal.DeletionSignedRoutes.best_nondominated',
             'NPFormal.DeletionSignedRoutes.best_covers',
             'NPFormal.DeletionSignedRoutes.subsetSum',
             'NPFormal.DeletionSignedRoutes.knapsack',
             'NPFormal.DeletionSignedRoutes.partition'),
            cnf_consumers,
            ('exact',),
            'Complete Pareto frontier after each fixed exact numeric suffix over 48 requests. '
            'Includes both SAT widths, every budget and graph request, and the options to use '
            'or bypass a supplied checked cover. All candidate witness codecs compose on '
            'the signed source. Comparisons use final declared size vectors.',
        ),
        (
            'deletion-signed-mixed-numeric-portfolio',
            mixed_numeric.RECEIPT,
            mixed_numeric.DECLARATIONS,
            cnf_consumers,
            ('decision', 'exact', 'conditional_raw_division'),
            'All 48 signed CNF requests paired with both positional suffixes, compared on '
            'each completed Subset Sum, Knapsack and Partition size vector. The mixed-only '
            'menu retains the same nondominated vectors. Checked-cover use is optional and '
            'raw Partition admits filtering by the actual orientation divisor.',
        ),
    )
    tested = {r['id'] for r in data['implementations'] if r.get('status') == 'tested'}
    components = []
    for identifier, receipt_paths, declarations, consumers, contracts, scope in specifications:
        if not tested.issuperset(consumers):
            continue
        sources = (receipt_paths,) if isinstance(receipt_paths, str) else receipt_paths
        for receipt_path in sources:
            receipt = current_focused_receipt(receipt_path, declarations)
            if receipt is not None:
                break
        else:
            continue
        if identifier == 'deletion-numeric-route-frontier':
            if receipt['replay'].get('cross_language_numeric_replay'):
                scope += ' Replay compares the complete numeric instances, size vectors, frontiers and witness data.'
            else:
                scope += ' Python routes have independent finite checks. Executable Lean-to-Python comparison remains open.'
        components.append(dict(
            id=identifier, evidence='kernel_checked_component', verification=receipt_path,
            theorems=list(declarations), primitive_consumers=list(consumers),
            applicable_contracts=list(contracts), scope=scope,
            full_primitive_optimality=False, full_route_optimality=False,
            strict_division_helper_minimum_proved=False,
        ))
        if identifier in ('deletion-signed-numeric-frontier', 'deletion-signed-mixed-numeric-portfolio'):
            components[-1]['scoped_route_cells'] = [
                dict(source=source,target=target)
                for source in sorted({row['source'] for row in cnf_rows})
                for target in ('subset-sum','knapsack','partition')
            ]
    receipt_path = 'results/graph-deletion-sat-source-lean.json'
    primitive_theorems = ('NPFormal.DeletionSatSource.fanReduction',
                          'NPFormal.DeletionSatSource.portReduction')
    receipt = current_focused_receipt(receipt_path, primitive_theorems)
    if receipt is not None:
        from np.research.graph_deletion.typed_routes import TARGETS, compile_routes
        from np.routing import route_registry
        _, route_theorems, exact_routes = compile_routes(data, route_registry())
        if (exact_routes == receipt.get('typed_route_ids')
                and set(route_theorems) <= receipt['audited_declarations'].keys()):
            components.append(dict(
                id='deletion-sat-source-routes', evidence='kernel_checked_component',
                verification=receipt_path, theorems=[*primitive_theorems, *route_theorems],
                primitive_consumers=['GD02-' + target for target in TARGETS],
                exact_route_consumers=exact_routes, applicable_contracts=['exact'],
                scope='Lean composes the typed mixed-bundle SAT-to-deletion adapters with the '
                      'registered typed prefixes. Each route has both ordinary witness inverses '
                      'and a factor-one count law. Python adapter correspondence is checked '
                      'on finite labeled inventories.',
                full_primitive_optimality=False, full_route_optimality=False,
            ))
    return components


def checked_generated_routes(receipt, data, select, generate, namespace):
    from np.routing import route_registry

    routes = route_registry()
    _, _, names, ids = generate(data, routes)
    theorems = [f'NPFormal.{namespace}.{name}{suffix}' for name in names
                for suffix in ('', '_factor', '_witnesses')]
    if (ids != receipt.get('routes') or receipt.get('route_steps') !=
            {r['id']: r['steps'] for r in select(routes)}
            or not set(theorems) <= receipt['audited_declarations'].keys()):
        return None
    return ids, theorems


def set_cover_components(data):
    from np.research.set_cover_ilp.routes import NAMESPACE, PRIMITIVE_THEOREMS, STEPS, generate, selected

    receipt_path = 'results/set-cover-ilp-lean.json'
    closed_sizes = ('NPFormal.SetCoverILP.transpose_incidences', 'NPFormal.SetCoverILP.hitting_nonzeros',
                    'NPFormal.SetCoverILP.graph_incidences', 'NPFormal.SetCoverILP.payload_formula')
    minimum = ('NPFormal.MinimalCoverage.ilp_minimum', 'NPFormal.MinimalCoverage.emitted_minimum',
               'NPFormal.MinimalCoverage.empty_frontier', 'NPFormal.SetCoverILP.fixed_budget_minimum')
    guarded = ('NPFormal.GuardedCoverage.parameters', 'NPFormal.GuardedCoverage.constant_minimum',
               'NPFormal.GuardedCoverage.dominates_fixed', 'NPFormal.GuardedCoverage.zero_only')
    from np.research.set_cover_ilp.verify_sparse import EXTREME_THEOREMS, RESOLVED_THEOREMS, THEOREMS as sparse_theorems
    sparse_path = 'results/set-cover-sparse-count-lean.json'
    sparse = []
    if current_focused_receipt(sparse_path, sparse_theorems) is not None:
        sparse.append(dict(
            id='sparse-hitting-set-dense-count-capacity', evidence='kernel_checked_component',
            verification=sparse_path, theorems=list(sparse_theorems), primitive_consumers=['SC02-hitting-set'],
            applicable_contracts=['decision', 'exact', 'strict_division'],
            scope='For a binary-declared universe of size n, no indexed sets and budget n-1, '
                  'the count is 2^n-1. Every dense Boolean ILP with a positive uniform count '
                  'factor has payload at least n+1 for n at least two. The complemented '
                  'one-row codec attains the exact minimum. A free tag attains the n+2 bit '
                  'minimum for strict division, with factor two. '
                  'Decision alone attains zero payload on this family.',
            full_primitive_optimality=False, full_route_optimality=False,
        ))
    if current_focused_receipt(sparse_path, RESOLVED_THEOREMS) is not None:
        sparse.append(dict(
            id='resolved-set-cover-ilp-bounds', evidence='kernel_checked_component',
            verification=sparse_path, theorems=list(RESOLVED_THEOREMS),
            applicable_contracts=['decision', 'exact', 'strict_division'],
            scope='For a vacuous budget, the reference keeps the selection coordinates, omits '
                  'the budget row and attains all dense size minima among equivalent positive '
                   'coverage systems with independently equivalent inequalities. This is an exact '
                  'witness codec. For a negative budget or an empty obligation, every equivalent '
                  'decision or positive-factor target has zero witnesses, and the zero-coordinate '
                   'contradiction attains the unrestricted false-format minimum. These are '
                   'the branch proofs underlying the registered guarded dispatcher.',
            full_primitive_optimality=False, full_route_optimality=False,
        ))
    if current_focused_receipt(sparse_path, EXTREME_THEOREMS) is not None:
        sparse.append(dict(
            id='bounded-set-constant-count-contracts', evidence='kernel_checked_component',
            verification=sparse_path, theorems=list(EXTREME_THEOREMS),
            applicable_contracts=['decision', 'exact', 'strict_division'],
            scope='Every rejected input has an empty witness product for any positive divisor. '
                  'A zero budget with no obligations has exactly one source witness. The free-bit '
                  'target has two witnesses and attains the dense format minimum over all strict '
                  'uniform count factors. The exact zero-variable true target dominates it, so '
                  'the strict alternative is a proof reference.',
            full_primitive_optimality=False, full_route_optimality=False,
        ))
    receipt = current_focused_receipt(receipt_path, PRIMITIVE_THEOREMS + closed_sizes + minimum + guarded)
    if receipt is None:
        return sparse
    matched = checked_generated_routes(receipt, data, selected, generate, NAMESPACE)
    if matched is None:
        return sparse
    ids, route_theorems = matched
    return [
        dict(id='bounded-set-incidence-reductions', evidence='kernel_checked_component',
             verification=receipt_path, theorems=[*PRIMITIVE_THEOREMS, *closed_sizes, *route_theorems],
             primitive_consumers=list(STEPS), exact_route_consumers=ids, applicable_contracts=['exact'],
             scope='Indexed transpose in both directions, the two vertex-cover incidence adapters '
                   'and the two dense ILP adapters share ordinary witness inverses and exact composed '
                   'counts. Finite replay checks the labeled Python targets and both witness maps.',
             full_primitive_optimality=False, full_route_optimality=False),
        dict(id='bounded-set-fixed-budget-ilp-minimum', evidence='kernel_checked_component',
             verification=receipt_path, theorems=list(minimum),
             primitive_consumers=['SC02-set-cover', 'SC02-hitting-set'], applicable_contracts=['exact'],
             scope='On the live active-budget branch, retain all selection coordinates and the budget inequality. Allow '
                   'any equivalent positive obligation system and one equivalent inequality per support. '
                   'The distinct minimal supports force the row bound. The emitter simultaneously '
                   'minimizes rows, nonzeros, both signed field widths and dense bit payload in this class.',
             full_primitive_optimality=False, full_route_optimality=False),
        dict(id='bounded-set-guarded-ilp', evidence='kernel_checked_component',
             verification=receipt_path, theorems=list(guarded),
             primitive_consumers=['SC02-set-cover', 'SC02-hitting-set'],
             applicable_contracts=['decision', 'exact'],
             scope='The registered dispatcher has a bijection on each branch and all six exact '
                   'dense size coordinates. It dominates the fixed-budget compiler. Its '
                   'constant branches attain the format minima and its vacuous-budget branch '
                   'uses the minimum positive support system on the retained coordinates.',
             full_primitive_optimality=False, full_route_optimality=False),
        *sparse,
    ]


def registered_deletion_components(data):
    from np.research.graph_deletion.registered_routes import DFVS, NAMESPACE, declarations, generate, selected, selected_counted
    from np.research.graph_deletion.verify_registered_routes import BOUNDS, BRIDGES
    from np.routing import route_registry

    path = 'results/graph-deletion-registered-routes-lean.json'
    receipt = current_focused_receipt(path, BOUNDS + BRIDGES)
    if receipt is None:
        return []
    matched = checked_generated_routes(receipt, data, lambda catalogue: selected(data, catalogue), generate, NAMESPACE)
    if matched is None:
        return []
    exact_routes, theorems = matched
    counted = selected_counted(data, route_registry())
    if (receipt.get('counted_routes') != [r['id'] for r in counted] or
            receipt.get('counted_steps') != {r['id']: r['steps'] for r in counted}):
        return []
    common = dict(
        evidence='kernel_checked_component', verification=path,
        full_primitive_optimality=False, full_route_optimality=False,
    )
    return [
        dict(id='registered-deletion-compiler-routes', theorems=[*BRIDGES,*theorems],
             primitive_consumers=[*declarations(data),DFVS], exact_route_consumers=exact_routes,
             uniform_count_route_consumers=[r['id'] for r in counted],
             applicable_contracts=['exact','strict_division'], strict_factor=2,
             scope='The four graph-deletion predicates share a signed-budget adapter. '
                   'All registered CNF recipes and the bidirected tuple-graph compiler '
                   'have typed witness inverses. The raw NAE suffix supplies one global '
                   'factor-two tag to the counted compositions.',
             **common),
        dict(id='deletion-reciprocal-arc-minimum', theorems=list(BOUNDS[:3]), primitive_consumers=[DFVS],
             applicable_contracts=['decision','exact'], lower_bounds={'arcs':'2m'},
             upper_bounds={'arcs':'2m'},
             scope='For a fixed simple undirected base with m edges, same-label loopless '
                   'directed graphs whose feasible deletion masks equal all base cover '
                   'masks need both arcs of each base edge. The registered bidirected '
                   'construction attains the arc bound.',
             **common),
    ]


def registered_matching_components(data):
    from np.research.set_matching.registered_routes import NAMESPACE, STEPS, generate, selected
    from np.research.set_matching.verify_registered_routes import BOUNDS, BRIDGES
    from np.routing import route_registry

    path = 'results/matching-registered-routes-lean.json'
    receipt = current_focused_receipt(path, BOUNDS + BRIDGES)
    if receipt is None:
        return []
    matched = checked_generated_routes(receipt, data, lambda catalogue: selected(data, catalogue), generate, NAMESPACE)
    if matched is None:
        return []
    exact_routes, theorems = matched
    counted = selected(data, route_registry(), counted=True)
    if (receipt.get('counted_routes') != [r['id'] for r in counted] or
            receipt.get('counted_steps') != {r['id']: r['steps'] for r in counted}):
        return []
    common = dict(evidence='kernel_checked_component', verification=path,
                  full_primitive_optimality=False, full_route_optimality=False)
    return [
        dict(id='registered-matching-routes', theorems=[*BRIDGES,*theorems], primitive_consumers=list(STEPS),
             exact_route_consumers=exact_routes, uniform_count_route_consumers=[r['id'] for r in counted],
             applicable_contracts=['exact','strict_division'], strict_factor=2,
             scope='Raw distinct matching rows use the same membership bits through threshold matching, '
                   'X3C and packing. The X3C compiler uses checked exact-cover recipes. '
                   'A raw NAE suffix supplies one global factor-two tag.', **common),
        dict(id='matching-private-binary-minimum', theorems=list(BOUNDS[:5]),
             primitive_consumers=['SM10-1-in-3sat','SM10-positive-1-in-3sat'], applicable_contracts=['exact'],
             lower_bounds={'part_size':2, 'triples':4}, upper_bounds={'part_size':2, 'triples':4},
             scope='An isolated balanced gadget with distinct triples that independently encodes one '
                   'free bit needs at least two elements in each part and four triples. The four-row '
                   'unused-variable component has exactly two matchings.', **common),
        dict(id='matching-distinct-port-minimum', theorems=[BOUNDS[5]], primitive_consumers=['SM05'],
             applicable_contracts=['exact'], lower_bounds={'universe':'3q'}, upper_bounds={'universe':'3q'},
             scope='An X3C incidence translation with an injective label for each element of the '
                   'three size-q parts needs 3q labels. The offset encoding attains the universe and '
                   'identifier-width bounds in this class.', **common),
        dict(id='matching-identity-threshold-minimum', theorems=list(BOUNDS[6:]), primitive_consumers=['SM06'],
             applicable_contracts=['exact'], lower_bounds={'threshold_bits':'signed_width(q)'},
             upper_bounds={'threshold_bits':'signed_width(q)'},
             scope='With the same parts, triples and membership word, a satisfiable positive-size '
                   'perfect matching input requires threshold q. At q=0 the bound 0 attains the '
                   'minimum signed width. These claims apply to inputs with a perfect matching.', **common),
    ]


def matching_ilp_components(data):
    from np.research.set_matching import registered_matching_ilp as recipes
    from np.research.set_matching.verify_matching_ilp import BOUNDS, BRIDGES, RECEIPT, SIZES

    receipt = current_focused_receipt(RECEIPT, BRIDGES+SIZES+BOUNDS)
    if receipt is None:
        return []
    matched = checked_generated_routes(receipt,data,lambda catalogue: recipes.selected(data,catalogue),
                                       recipes.generate,recipes.NAMESPACE)
    if matched is None:
        return []
    routes,theorems = matched
    common = dict(evidence='kernel_checked_component',verification=RECEIPT,
                  full_primitive_optimality=False,full_route_optimality=False)
    return [
        dict(id='matching-incidence-ilp-exact',theorems=[*BRIDGES,*SIZES,*theorems],
             primitive_consumers=list(recipes.STEPS),exact_route_consumers=routes,
             applicable_contracts=['exact'],
             scope='Set packing, threshold matching, X3C and perfect matching preserve their '
                   'indexed selection words. Identical sorted incidence supports share their '
                   'constraints. Singleton capacity rows are omitted. Missing coverage and '
                   'thresholds above the selection width use the fixed false instance. '
                   'Lean checks the live dense field, row and payload formulas.', **common),
        dict(id='matching-ilp-full-cube-and-rejection-minima',theorems=list(BOUNDS),
             primitive_consumers=['SM09-set-packing','SM09-3-dimensional-matching'],
             applicable_contracts=['decision','exact','strict_division'],
             scope='For a nonpositive threshold with no active overlap support, all t selection '
                   'bits are free. The dense Boolean ILP minima use zero rows and t variables '
                   'for exact counting, t+1 for strict positive uniform division, and zero '
                   'for decision. A free extra bit attains factor two. A threshold above t '
                   'attains the fixed false format minimum for every positive count factor '
                   'and for decision. These bounds apply to those input regimes.', **common),
    ]


def clique_partition_components(data):
    from np.research.clique_partitions import registered_routes as recipes
    from np.research.clique_partitions.verify import BOUNDS, BRIDGES, DOMAIN_BOUNDS, RECEIPT

    receipt = current_focused_receipt(RECEIPT, BRIDGES+BOUNDS+DOMAIN_BOUNDS)
    if receipt is None or receipt['direct_variants'] != [*recipes.STEPS,*recipes.COMPLEMENTS]:
        return []
    matched = checked_generated_routes(receipt,data,lambda catalogue: recipes.selected(data,catalogue),
                                       recipes.generate,recipes.NAMESPACE)
    if matched is None:
        return []
    routes,theorems = matched
    common = dict(evidence='kernel_checked_component',verification=RECEIPT,
                  full_primitive_optimality=False,full_route_optimality=False)
    return [
        dict(id='clique-partition-witness-maps',theorems=[*BRIDGES,*theorems],
             primitive_consumers=[*recipes.STEPS,*recipes.COMPLEMENTS],
             exact_route_consumers=routes,applicable_contracts=['exact'],
             scope='Canonical unordered partitions correspond to normalized coloring words on '
                   'the complement. Signed bounds, the empty graph and the rejected input '
                   'are included. The SAT compiler preserves all declared variables through '
                   'normalization and the palette or matching branch.', **common),
        dict(id='clique-partition-free-cube-minima',theorems=list(BOUNDS),
             primitive_consumers=['CP01-sat-matching','CP01-3sat-matching'],
             applicable_contracts=['decision','exact','strict_division'],
             scope='For n free Boolean bits, every clique partition target with the exact '
                   'count has at least n edges, and every strict positive uniform target '
                   'has at least n+1 edges. Matchings attain both bounds, with factor two '
                   'in the strict case. Vertex minima also hold for degree-at-most-one '
                   'targets. The empty true target attains the decision size minima.', **common),
        dict(id='clique-partition-binary-label-minimum',theorems=list(DOMAIN_BOUNDS),
             primitive_consumers=['CP04-sat-binary','CP04-3sat-binary'],
             applicable_contracts=['exact'],
             scope='On the complete graph every triangular label domain is realized. Each '
                   'row with a standalone decoder needs at least the bit length of the '
                   'largest label. The bit codec attains it and uses zero bits for a '
                   'singleton. This bounds the raw label fields before circuit emission.', **common),
    ]


def clique_partition_cnf_components(data):
    from np.research.clique_partitions import partition_cnf_routes as recipes
    from np.research.clique_partitions.verify_partition_cnf import BRIDGES, MINIMA, RECEIPT
    from np.research.clique_partitions import verify_partition_one_hot as one_hot
    from np.research.clique_partitions import verify_one_hot_comparison as comparison
    from np.research.clique_partitions import verify_numeric_frontier as numeric
    from np.research.clique_partitions import verify_four_payload as four
    from np.research.clique_partitions import verify_mixed_numeric as mixed_numeric

    one_hot_components = []
    receipt = current_focused_receipt(one_hot.RECEIPT,one_hot.DECLARATIONS)
    if receipt is not None and set(receipt['direct_variants']) == set(one_hot.MODES):
        one_hot_components.append(dict(
            id='clique-partition-one-hot-cnf-exact', evidence='kernel_checked_component',
            verification=one_hot.RECEIPT, theorems=list(one_hot.DECLARATIONS),
            primitive_consumers=receipt['direct_variants'], applicable_contracts=['exact'],
            semantic_verification=True, exact_parameters_verified=True,
            scope='The triangular one-hot domains use either explicit pair conflicts or '
                  'functional prefix counters. Positive labels require their immediate '
                  'predecessor on an earlier vertex. Nonedges forbid equal labels. Lean '
                  'verifies both ordinary witness inverses and width and size accounting.',
            full_primitive_optimality=False,full_route_optimality=False,
        ))
    if current_focused_receipt(comparison.RECEIPT,comparison.DECLARATIONS) is not None:
        one_hot_components.append(dict(
            id='clique-partition-two-block-layout-comparison', evidence='kernel_checked_component',
            verification=comparison.RECEIPT, theorems=list(comparison.DECLARATIONS),
            primitive_consumers=[*recipes.STEPS,*one_hot.MODES], applicable_contracts=['decision','exact'],
            scope='On complete graphs with effective block bound two, the binary cube '
                  'strictly improves the clause coordinate of either one-hot layout '
                  'and weakly improves variables, occurrences and width. The cube '
                  'attains the exact variable and zero-row lower bounds in this scenario.',
            full_primitive_optimality=False,full_route_optimality=False,
        ))

    numeric_receipt = current_focused_receipt(numeric.RECEIPT,numeric.DECLARATIONS)
    if numeric_receipt is not None and numeric_receipt['registered_routes'] == numeric.current_routes():
        by_destination = numeric_receipt['registered_routes']
        one_hot_components.extend((
            dict(id='clique-partition-numeric-route-frontier', evidence='kernel_checked_component',
                 verification=numeric.RECEIPT,
                 theorems=[name for name in numeric.DECLARATIONS if '.PartitionNumericFrontier.' in name],
                 exact_route_consumers=[route for routes in by_destination.values() for route in routes],
                 scoped_route_cells=[dict(source=numeric.plans.SOURCE,target=q) for q in sorted(by_destination)],
                 applicable_contracts=['decision','exact','conditional_raw_division'],
                 scope='Eight positional compositions per endpoint, using the five CP04 prefixes and '
                       'each exact SAT-to-3SAT detour. The complete finite frontier retains every '
                       'nondominated final item, width and payload vector. Both exact witness inverses '
                       'compose. Raw Partition orientation has factor one on empty tapes and two '
                       'otherwise, on the same numeric instances as the exact quotient.',
                 full_primitive_optimality=False,full_route_optimality=False),
            dict(id='clique-partition-numeric-cube-minima', evidence='kernel_checked_component',
                 verification=numeric.RECEIPT,
                 theorems=[name for name in numeric.DECLARATIONS if '.PartitionNumericCube.' in name],
                 scoped_route_cells=[dict(source=numeric.plans.SOURCE,target=q) for q in ('subset-sum','knapsack')],
                 applicable_contracts=['decision','exact','strict_division'],
                 scope='For complete graphs with effective block bound two, the zero-integer '
                       'references attain every declared field and payload minimum over all targets '
                       'of the corresponding numeric relation. Exact counting uses n-1 items. '
                       'Strict uniform recovery needs n items and attains that bound with divisor two. '
                       'Decision needs zero items. The exact reference strictly improves the item '
                       'coordinate of every compared positional route.',
                 full_primitive_optimality=False,full_route_optimality=False),
        ))

    if current_focused_receipt(four.RECEIPT,four.DECLARATIONS) is not None:
        one_hot_components.append(dict(
            id='clique-partition-four-vertex-partition-payload', evidence='kernel_checked_component',
            verification=four.RECEIPT, theorems=list(four.DECLARATIONS),
            scoped_route_cells=[dict(source=numeric.plans.SOURCE,target='partition')],
            applicable_contracts=['decision','exact','strict_division'],
            scope='On the complete four-vertex graph with effective block bound two, direct codecs '
                  'attain the minimum dense positive-weight Partition payload. Normalized exact and '
                  'strict division take 14 and 16 bits. Raw exact and strict division take 10 and 14 '
                  'bits. Decision takes zero bits. Both strict minima are attained with divisor two. '
                  'The theorem minimizes payload within each witness convention.',
            full_primitive_optimality=False,full_route_optimality=False,
        ))

    mixed_receipt = current_focused_receipt(mixed_numeric.RECEIPT, mixed_numeric.DECLARATIONS)
    if mixed_receipt is not None and mixed_receipt['registered_routes'] == numeric.current_routes():
        one_hot_components.append(dict(
            id='clique-partition-mixed-route-frontier', evidence='kernel_checked_component',
            verification=mixed_numeric.RECEIPT, theorems=list(mixed_numeric.DECLARATIONS),
            scoped_route_cells=[dict(source=numeric.plans.SOURCE,target=q) for q in sorted(numeric.plans.TAILS)],
            applicable_contracts=['decision','exact','conditional_raw_division'],
            scope='Eight exact CP04 prefix routes each paired with both positional suffixes. '
                  'The mixed-only menu retains exactly the nondominated final size vectors, '
                  'including within each raw Partition divisor class. The exact direct cube '
                  'strictly improves every positional choice for the complete two-block Subset Sum '
                  'and Knapsack instances.',
            full_primitive_optimality=False,full_route_optimality=False,
        ))

    receipt = current_focused_receipt(RECEIPT, BRIDGES+MINIMA)
    if receipt is None or receipt['direct_variants'] != list(recipes.STEPS):
        return one_hot_components
    matched = checked_generated_routes(receipt,data,lambda catalogue: recipes.selected(data,catalogue),
                                       recipes.generate,recipes.NAMESPACE)
    if matched is None:
        return one_hot_components
    routes,theorems = matched
    common = dict(evidence='kernel_checked_component',verification=RECEIPT,
                  full_primitive_optimality=False,full_route_optimality=False)
    return one_hot_components + [
        dict(id='clique-partition-binary-cnf-exact',theorems=[*BRIDGES,*theorems],
             primitive_consumers=list(recipes.STEPS),exact_route_consumers=routes,
             applicable_contracts=['exact'],
             scope='The actual binary compiler packs triangular domains, tracks a prefix maximum, '
                   'and forbids equal words on nonedges. Total shared gates and private clause '
                   'prefixes give both ordinary witness inverses. The signed constant branches, '
                   'width-three layout and complete two-block shortcut are included.', **common),
        dict(id='clique-partition-cnf-cube-minima',theorems=list(MINIMA),
             primitive_consumers=list(recipes.STEPS),applicable_contracts=['decision','exact','strict_division'],
             scope='A complete n-vertex graph with effective bound two has a free cube of n-1 '
                   'bits. Over all CNF outputs, exact counting requires at least n-1 variables '
                   'and strict positive uniform recovery needs at least n. Clause-free targets '
                   'attain these minima, with a factor-two comparison for strict recovery. '
                   'The zero-dimensional true target attains the decision bound. On a certified '
                   'rejection branch the empty clause attains the one-clause lower bound.', **common),
    ]


def normalized_color_route_components(data):
    """Keep normalized sources separate from labeled colors and the raw grid."""
    from np.research.color_tables import normalized_routes as routes, verify_normalized_routes as audit
    from np.routing import route_registry

    receipt = current_focused_receipt(audit.RECEIPT, routes.PROBES)
    if receipt is None or not set(audit.INPUTS + audit.DEPENDENCIES) <= receipt['sha256'].keys():
        return []
    catalogue = route_registry()
    rows = routes.selected(data, catalogue)
    program, _, names, ids = routes.generate(data, catalogue)
    audited = receipt['audited_declarations']
    if (receipt.get('program_sha256') != hashlib.sha256(program.encode()).hexdigest()
            or receipt.get('routes') != ids
            or receipt.get('route_steps') != {r['id']: r['steps'] for r in rows}
            or receipt.get('factors') != {r['id']: routes.factors(r) for r in rows}
            or set(receipt.get('profiles', {})) != set(ids)
            or not set(routes.theorems(names)) <= audited.keys()
            or any(set(xs) - {'propext', 'Quot.sound', 'Classical.choice'} for xs in audited.values())):
        return []
    for row in rows:
        report = receipt['profiles'][row['id']]
        # Empty graph, infeasible K4 and, outside the large tour layouts,
        # two isolated vertices with exactly two restricted-growth words.
        live = int(not routes.raw.large_layout(row))
        if (report.get('profiles') != 2 + live or report.get('negative') != 1
                or report.get('positive') != 1 + live or report.get('multiple', 0) != live
                or report.get('originals') != 1 + 2 * live
                or report.get('lifts') != (1 + 2 * live) * row.get('count_factor', 1)):
            return []
    results = []
    for kind, key, contract in (('bijective', 'exact_route_consumers', 'exact'),
                                ('constant_factor', 'uniform_count_route_consumers', 'strict_division')):
        group = [(r, name) for r, name in zip(rows, names, strict=True) if r['counting'] == kind]
        if group:
            results.append(dict(
                id='normalized-coloring-routes-' + contract, evidence='kernel_checked_component',
                verification=audit.RECEIPT, applicable_contracts=[contract],
                theorems=[*routes.PROBES, *routes.theorems(name for _, name in group)],
                primitive_consumers=list(routes.STEPS), semantic_verification=True,
                scope='Compose the restricted-growth coloring compiler with typed downstream maps. '
                      'The witness equivalence, multiplicity and two finite enumeration laws '
                      'hold for every source instance. The Python comparison uses bounded examples.',
                full_primitive_optimality=False, full_route_optimality=False,
                **{key: [r['id'] for r, _ in group]}))
    return results


def raw_coloring_cnf_components(data):
    from np.research.color_tables import raw_coloring_routes as recipes
    from np.research.color_tables.verify_raw_coloring import BRIDGES, MINIMA, RECEIPT
    from np.research.color_tables import verify_normalized_layout as normalized
    from np.research.color_tables import verify_normalized_cnf as normalized_cnf

    layouts = []
    receipt = current_focused_receipt(normalized.RECEIPT,normalized.DECLARATIONS)
    selected = [r['id'] for r in normalized.selected(data)]
    if receipt is not None and receipt['direct_variants'] == selected:
        layouts.append(dict(
            id='normalized-coloring-label-width', evidence='kernel_checked_component',
            verification=normalized.RECEIPT, theorems=list(normalized.DECLARATIONS),
            primitive_consumers=selected, applicable_contracts=['exact'],
            lower_bounds={'uniform_positive_field_width':'max(1,bit_length(min(n,k)-1))'},
            upper_bounds={'uniform_positive_field_width':'max(1,bit_length(min(n,k)-1))'},
            scope='On edgeless graphs of positive order each label below min(n,k) is '
                  'realized in the final row. A positive uniform field width and '
                  'standalone row decoder therefore need the emitted width. The '
                  'palette cap and normalization predicate are checked.',
            full_primitive_optimality=False,full_route_optimality=False,
        ))
    receipt = current_focused_receipt(normalized_cnf.RECEIPT,normalized_cnf.DECLARATIONS)
    if receipt is not None and receipt['direct_variants'] == selected:
        layouts.append(dict(
            id='normalized-coloring-cnf-exact', evidence='kernel_checked_component',
            verification=normalized_cnf.RECEIPT, theorems=list(normalized_cnf.DECLARATIONS),
            primitive_consumers=selected, applicable_contracts=['exact'],semantic_verification=True,
            scope='The normalized-coloring compiler checks consecutive label introduction '
                  'using stored ripple increments and equality comparisons. The proof covers '
                  'both SAT widths, both source palettes, both witness inverses, and all '
                  'constant cases. Replay checks clause order and the full closed size vector.',
            full_primitive_optimality=False,full_route_optimality=False,
        ))

    receipt = current_focused_receipt(RECEIPT, BRIDGES+MINIMA)
    if receipt is None or receipt['direct_variants'] != list(recipes.STEPS):
        return layouts
    matched = checked_generated_routes(receipt,data,lambda catalogue: recipes.selected(data,catalogue),
                                       recipes.generate,recipes.NAMESPACE)
    if matched is None:
        return layouts
    routes,theorems = matched
    common = dict(evidence='kernel_checked_component',verification=RECEIPT,
                  full_primitive_optimality=False,full_route_optimality=False)
    return layouts + [
        dict(id='raw-three-color-inclusion',theorems=['NPFormal.RawColorWords.includeThree'],
             primitive_consumers=[r['id'] for r in data['implementations'] if r['function']=='color_inclusion'
                                  and r['source']=='3-coloring' and r['target']=='graph-coloring'],
             applicable_contracts=['exact'],semantic_verification=True,
             scope='Retain the complete input graph and the labeled coloring word. The graph '
                   'coloring instance carries palette size three explicitly.', **common),
        dict(id='raw-coloring-cnf-exact',theorems=[*BRIDGES,*theorems],primitive_consumers=list(recipes.STEPS),
             applicable_contracts=['exact'],exact_route_consumers=routes,
             scope='The raw labeled graph-coloring and 3-coloring frontends use the same binary '
                   'fields, prefix comparisons and asserted disjunctions of edge parities. The '
                   'checked constant cases include an empty graph, an empty palette and a '
                   'complete graph exceeding its palette. The proof preserves variable IDs '
                   'and allocation order and checks the width-three bound and size equations.', **common),
        dict(id='raw-coloring-edgeless-variable-minima',theorems=list(MINIMA),primitive_consumers=list(recipes.STEPS),
             applicable_contracts=['exact','strict_division'],
             scope='For an edgeless n-vertex graph with positive palette size k, a positional '
                   'rank and an interval CNF attain the unrestricted exact variable minimum '
                   'ceil(log2(k^n)). Strict positive uniform recovery needs one additional '
                   'variable, and a factor-two interval attains the bound. A power-of-two '
                   'count gives clause-free attainments in either width mode. This is a '
                   'reference for the edgeless class. The registered frontend uses its '
                   'ordinary per-vertex layout.', **common),
    ]


def hamiltonian_path_verifier_components(data):
    from np.research.native_hamiltonian_paths import path_verifier_routes as recipes
    from np.research.native_hamiltonian_paths.verify_path_verifier import BRIDGES, COMPARISONS, RECEIPT

    receipt = current_focused_receipt(RECEIPT, BRIDGES+COMPARISONS)
    if receipt is None or receipt['direct_variants'] != list(recipes.STEPS):
        return []
    matched = checked_generated_routes(receipt,data,lambda catalogue: recipes.selected(data,catalogue),
                                       recipes.generate,recipes.NAMESPACE)
    if matched is None:
        return []
    routes,theorems = matched
    common = dict(evidence='kernel_checked_component',verification=RECEIPT,
                  full_primitive_optimality=False,full_route_optimality=False)
    return [
        dict(id='hamiltonian-path-verifier-exact',theorems=[*BRIDGES,*theorems],
             primitive_consumers=list(recipes.STEPS),applicable_contracts=['exact'],exact_route_consumers=routes,
             scope='The three path frontends share a position-major permutation matrix with '
                   'nonedge exclusions, undirected endpoint normalization and optional endpoint pins. '
                   'The proof includes constant outputs, exact prefix narrowing and live size formulas.', **common),
        dict(id='hamiltonian-path-verifier-comparisons',theorems=list(COMPARISONS),
             primitive_consumers=list(recipes.STEPS),applicable_contracts=['exact','strict_division'],
             scope='A compact exact reference omits diagonal transition clauses and, for undirected paths, '
                   'equal-endpoint orientation exclusions already implied by the permutation matrix. '
                   'The strict variant applies to undirected inputs of order at least two. It saves '
                   'the remaining orientation clauses and recovers the raw count with a reversal tag of factor two. '
                   'These comparisons cover the registered layout and the reference layouts in their stated regimes.', **common),
    ]


def long_walk_cnf_components(data):
    from np.research.long_walks.verify_walk_live import BRIDGES, MINIMA, RECEIPT, entries

    receipt = current_focused_receipt(RECEIPT, BRIDGES+MINIMA)
    if receipt is None:
        return []
    variants = [row['id'] for row in entries(data)]
    if receipt['direct_variants'] != variants:
        return []
    common = dict(evidence='kernel_checked_component',verification=RECEIPT,applicable_contracts=['exact'],
                  full_primitive_optimality=False,full_route_optimality=False)
    return [
        dict(id='long-walk-cnf-live',theorems=list(BRIDGES),primitive_consumers=variants,
             scope='The live LW02 path and cycle encodings share a typed sentinel codec, position '
                   'row layout, terminal checks and fully defined one-hot counters. The path singleton '
                   'layout is separately exact on edgeless graphs. These proofs cover those branches.', **common),
        dict(id='long-walk-cnf-row-frontier',theorems=list(MINIMA),primitive_consumers=variants,
             scope='The scoped comparison varies only the two registered one-hot layouts of a row '
                   'under a fixed width cap. Edgeless positive singleton counts attain the unrestricted '
                   'variable minimum in ordinary CNF. A width-three restriction can add prefix variables.', **common),
    ]


def registered_walk_components(data):
    from np.research.long_walks import registered_walk_routes as recipes
    from np.research.long_walks import verify_narrow_frontier as narrow
    from np.research.long_walks import verify_complete_rank as ranked
    from np.research.long_walks import verify_knapsack_factor as counted
    from np.research.long_walks import verify_knapsack_payload as payload
    from np.research.long_walks import verify_fifteen_frontier as fifteen
    from np.research.long_walks.verify_registered_walk_routes import BRIDGES, MINIMA, RECEIPT

    receipt = current_focused_receipt(RECEIPT, BRIDGES+MINIMA)
    if receipt is None or receipt['direct_variants'] != list(recipes.steps(data)):
        return []
    matched = checked_generated_routes(receipt,data,lambda catalogue: recipes.selected(data,catalogue),
                                       recipes.generate,recipes.NAMESPACE)
    if matched is None:
        return []
    routes,theorems = matched
    common = dict(evidence='kernel_checked_component',verification=RECEIPT,
                  full_primitive_optimality=False,full_route_optimality=False)
    frontier = []
    if current_focused_receipt(narrow.RECEIPT,narrow.DECLARATIONS) is not None:
        frontier.append(dict(
            id='long-walk-narrow-prefix-frontier', evidence='kernel_checked_component',
            verification=narrow.RECEIPT, theorems=list(narrow.DECLARATIONS),
            primitive_consumers=[f'LW02-{source}-{suffix}' for source in recipes.VIEWS
                                 for suffix in ('sat-direct','3sat-compact')],
            scoped_route_cells=[dict(source=s,target='3sat') for s in recipes.VIEWS],
            applicable_contracts=['decision','exact','strict_division'],
            scope='On the live LW02 branch, compare native compact, the pair-guarded short chain '
                  'and the full exact chain. All three are bijective, and the complete vectors '
                  'give a coordinatewise minimum with the native compact layout. The same '
                  'comparison holds among their independent one-bit division references. '
                  'Typed dispatch uses the native fallback for the guarded route on other branches.',
            strict_factor=2, full_primitive_optimality=False, full_route_optimality=False,
        ))
    if current_focused_receipt(ranked.RECEIPT,ranked.DECLARATIONS) is not None:
        common_rank = dict(evidence='kernel_checked_component',verification=ranked.RECEIPT,
                           theorems=list(ranked.DECLARATIONS),primitive_consumers=[],
                           applicable_contracts=['decision','exact','strict_division'],
                           strict_factor=2,full_primitive_optimality=False,full_route_optimality=False)
        frontier.extend((
            dict(id='complete-walk-ranked-cnf', **common_rank,
                 scoped_route_cells=[dict(source=s,target=t) for s in recipes.VIEWS for t in ('sat','3sat')],
                 scope='Complete undirected spanning paths and cycles have polynomial ordinal '
                       'witness bijections. The raw rank interval attains the arbitrary-target '
                       'variable minimum for exact and strict count recovery, and minimizes the '
                       'other raw coordinates under its fixed binary decoder. The width-three '
                       'routes attain the variable bounds on the auxiliary-free branch. '
                       'The positive decision class has the empty true target.'),
            dict(id='complete-walk-ranked-knapsack', **common_rank,
                 scoped_route_cells=[dict(source=s,target='knapsack') for s in recipes.VIEWS],
                 scope='Complete undirected spanning paths and cycles rank into a capacity-only '
                       'threshold on indexed items. Exact and factor-two routes attain the '
                       'arbitrary-target item lower bounds. The threshold weights and capacity '
                       'are minimal for the fixed binary rank decoder with the goal zero, '
                       'including the independent orientation tag. The decision target has no items.'),
        ))
    if current_focused_receipt(counted.RECEIPT,counted.DECLARATIONS) is not None:
        frontier.append(dict(
            id='complete-walk-knapsack-factor-minimum', evidence='kernel_checked_component',
            verification=counted.RECEIPT, theorems=list(counted.DECLARATIONS),
            primitive_consumers=[], scoped_route_cells=[dict(source=s,target='knapsack') for s in recipes.VIEWS],
            applicable_contracts=['strict_division'], strict_factor=13,
            scope='For 2520 complete spanning walk witnesses, the fixed minimum-width binary '
                  'rank decoder using capacity alone has minimum strict payload 35 at factor 13. '
                  'The theorem compares every integer factor greater than one. The 79-bit exact '
                  'interval uses three fewer items.',
            full_primitive_optimality=False, full_route_optimality=False,
        ))
    if current_focused_receipt(payload.RECEIPT,payload.DECLARATIONS) is not None:
        frontier.append(dict(
            id='complete-walk-knapsack-payload-minima', evidence='kernel_checked_component',
            verification=payload.RECEIPT, theorems=list(payload.DECLARATIONS),
            primitive_consumers=[], scoped_route_cells=[dict(source=s,target='knapsack') for s in recipes.VIEWS],
            applicable_contracts=['decision','exact','strict_division'], strict_factor=2,
            scope='On the 2520-witness complete spanning path and cycle inputs, decision needs '
                  'two bits. All exact and strictly uniform Knapsack targets require at least '
                  '27 and 29 integer payload bits respectively. The strict lower bound covers '
                  'every integer factor greater than one. The independent weight and profit '
                  'blocks attain both bounds. With all fields one bit wide, thirteen exact '
                  'and fourteen strict items are minimal and attained.',
            full_primitive_optimality=False, full_route_optimality=False,
        ))
    verified = current_focused_receipt(fifteen.RECEIPT,fifteen.DECLARATIONS)
    if verified is not None and verified['source_ids'] == list(fifteen.SOURCE_IDS):
        frontier.append(dict(
            id='ranked-fifteen-cnf-frontier', evidence='kernel_checked_component',
            verification=fifteen.RECEIPT, theorems=list(fifteen.DECLARATIONS), primitive_consumers=[],
            scoped_route_cells=[dict(source=s,target=t) for s in fifteen.SOURCE_IDS for t in ('sat','3sat')],
            applicable_contracts=['decision','exact','strict_division'], strict_factor=2,
            scope='For count 15*2^b, the width-four single-clause and width-two three-clause '
                  'tapes attain the entire raw CNF size frontier. The latter attains all '
                  '3SAT coordinates. Strict bounds quantify over every divisor greater than '
                  'one, with factor two attaining them. The 60-witness rank is verified for '
                  'complete spanning paths and cycles, complete undirected Hamiltonian paths '
                  'and cycles, and six-vertex TSP with budget at least six times the largest weight.',
            full_primitive_optimality=False, full_route_optimality=False,
        ))
    return [
        dict(id='long-walk-cnf-registered',theorems=[*BRIDGES,*theorems],
             primitive_consumers=list(recipes.steps(data)),applicable_contracts=['exact'],exact_route_consumers=routes,
             scope='The executable Lean preflight constructs connected-component and rooted-forest '
                   'certificates on simple undirected graphs. Typed witness maps cover all LW02 '
                   'branches and the registered exact compositions. Python bitmap discovery and '
                   'emission are compared by bounded replay.', **common),
        dict(id='long-walk-edgeless-cube-minima',theorems=list(MINIMA),
             primitive_consumers=['LW02-longest-path-sat-direct','LW02-longest-path-sat-compact',
                                  'LW02-longest-path-3sat-compact'],
             applicable_contracts=['decision','exact','strict_division'],
             scope='For an edgeless order-2^b path graph with a qualifying singleton, the '
                   'zero-variable true CNF attains the decision minimum. The registered index '
                   'attains the exact variable minimum b and zero clauses, occurrences and '
                   'width in both target modes. Strict uniform recovery needs at least b+1 '
                   'variables and a full cube of that width attains the bound with divisor '
                   'two. The same strict variable lower bound of ceil(log2(n))+1 holds '
                   'at arbitrary positive edgeless orders.', **common),
    ] + frontier


def cover_to_directed_components(data):
    from np.research.graph_deletion import verify_cover_to_directed as audit

    receipt = current_focused_receipt(audit.RECEIPT,audit.BRIDGES)
    if receipt is None:
        return []
    matched = checked_generated_routes(receipt,data,audit.selected,audit.generate,audit.NAMESPACE)
    if matched is None:
        return []
    routes,theorems = matched
    return [dict(
        id='cover-to-directed-deletion',theorems=[*audit.BRIDGES,*theorems],primitive_consumers=['GD01'],
        evidence='kernel_checked_component',verification=audit.RECEIPT,exact_route_consumers=routes,
        applicable_contracts=['exact'],full_primitive_optimality=False,full_route_optimality=False,
        scope='Bidirecting every edge preserves each cover mask and the signed bound. A loopless '
              'target on the same labels that agrees on acyclicity for every deletion mask must '
              'use both arcs of each input edge. The constructed target attains the 2m arc bound '
              'in this class.',
    )]


def registered_sm10_components(data):
    from np.research.set_matching.registered_sm10 import NAMESPACE, STEPS, generate, selected
    from np.research.set_matching.verify_registered_sm10 import PROOFS

    path = 'results/matching-sm10-lean.json'
    receipt = current_focused_receipt(path, PROOFS)
    if receipt is None:
        return []
    matched = checked_generated_routes(receipt, data, lambda catalogue: selected(data, catalogue), generate, NAMESPACE)
    if matched is None:
        return []
    routes, theorems = matched
    return [dict(
        id='exact-one-matching-witnesses', theorems=[*PROOFS,*theorems], primitive_consumers=list(STEPS),
        evidence='kernel_checked_component', verification=path, exact_route_consumers=routes,
        applicable_contracts=['exact'], full_primitive_optimality=False, full_route_optimality=False,
        scope='The signed and positive exact-one compilers share one typed theory of the actual '
              'numbered triples. The occurrence cycles, clause and filler incidence, and independent '
              'unused-variable components give inverse maps on full ordinary membership words.',
    )]


def registered_circuit_components(data):
    from np.research.circuits import registered_sat_circuit, registered_circuit_cnf
    from np.research.circuits import verify_registered_sat_circuit, verify_registered_circuit_cnf
    from np.research.circuits.verify_gate_minimum import DECLARATIONS
    from np.routing import route_registry

    recipes = (
        (registered_sat_circuit, verify_registered_sat_circuit, 'results/sat-circuit-lean.json',
         'sat-circuit-witnesses', 'sat-circuit-inversion-minimum', ['g','wires'],
         'Typed clauses emit the ordered negative-literal and OR banks and an optional final AND. '
         'Both witness directions preserve every original input bit on the live and true branches.',
         'Within a direct inversion bank that provides a named inversion for each negatively '
         'used input, one row and one wire per distinct negative input are necessary and attained.'),
        (registered_circuit_cnf, verify_registered_circuit_cnf, 'results/circuit-cnf-lean.json',
         'circuit-cnf-witnesses', 'circuit-cnf-reachable-gate-minimum', ['n','m','L'],
         'An ordered reachable-gate compiler preserves the exact signed clause tape and unique '
         'extensions with a shared constant, aliases, a left AND fold and optional OR-prefix lowering.',
         'The backward output slice is the least dependency-closed selection of raw nodes. '
         'Its gate count is minimum within dependency-closed selections of the original circuit.'),
    )
    components = []
    for recipe, audit, path, exact_id, bound_id, fields, exact_scope, bound_scope in recipes:
        receipt = current_focused_receipt(path, audit.BRIDGES + audit.BOUNDS)
        if receipt is None:
            continue
        matched = checked_generated_routes(receipt, data, lambda catalogue: recipe.selected(data, catalogue),
                                           recipe.generate, recipe.NAMESPACE)
        if matched is None:
            continue
        routes, theorems = matched
        common = dict(evidence='kernel_checked_component', verification=path, primitive_consumers=list(recipe.STEPS),
                      applicable_contracts=['exact'], full_primitive_optimality=False, full_route_optimality=False)
        counted = {}
        if recipe is registered_circuit_cnf:
            selected = recipe.selected(data, route_registry(), counted=True)
            ids = [row['id'] for row in selected]
            if (receipt.get('counted_routes') != ids or
                    receipt.get('counted_steps') != {row['id']:row['steps'] for row in selected}):
                continue
            counted = dict(uniform_count_route_consumers=ids, strict_factor=2,
                           applicable_contracts=['exact','strict_division'])
        components.extend((
            dict(id=exact_id, theorems=[*audit.BRIDGES,*theorems], exact_route_consumers=routes,
                 verified_parameters=fields, scope=exact_scope, **(common | counted)),
            dict(id=bound_id, theorems=list(audit.BOUNDS), scope=bound_scope, **common),
        ))
    path = 'results/circuit-gate-minimum-lean.json'
    if current_focused_receipt(path, DECLARATIONS) is not None:
        common = dict(evidence='kernel_checked_component', verification=path, applicable_contracts=['exact'],
                      full_primitive_optimality=False, full_route_optimality=False)
        components.extend((
            dict(id='circuit-and-layout-frontier', theorems=list(DECLARATIONS[:4]),
                 primitive_consumers=['B07-sat','B07-3sat'],
                 scope='For AND fan-in above two, signed single-gate De Morgan lowering strictly improves '
                       'variables, clauses and occurrences in unrestricted CNF. With binary prefix splitting '
                       'to width three, the fold uses the same variables and strictly fewer clauses and '
                       'occurrences. Both alternatives uniquely extend every input assignment.', **common),
            dict(id='circuit-helper-free-or-minimum', theorems=list(DECLARATIONS[4:]),
                 primitive_consumers=['B07-sat'],
                 lower_bounds={'clauses':'d+1','literal_occurrences':'3d+1','width':'d+1'},
                 scope='For d positive-arity distinct input pins and one output pin, define the full '
                       'OR table using CNF over exactly these pins. The direct full definition '
                       'simultaneously attains the three bounds.', **common),
        ))
    return components


def coverage_deletion_components(data):
    from np.research.set_cover_ilp.deletion_routes import NAMESPACE, generate, selected

    receipt_path = 'results/coverage-deletion-routes-lean.json'
    receipt = current_focused_receipt(receipt_path, ())
    if receipt is None:
        return []
    matched = checked_generated_routes(receipt, data, selected, generate, NAMESPACE)
    if matched is None:
        return []
    routes, theorems = matched
    return [dict(
        id='bounded-set-to-graph-deletion', evidence='kernel_checked_component',
        verification=receipt_path, theorems=theorems, exact_route_consumers=routes,
        applicable_contracts=['exact'],
        scope='The actual guarded Set Cover and Hitting Set ILP maps compose with the typed '
              '3SAT encoder and the three exact graph-deletion adapters. Dominating Set '
              'also uses the checked compressed incidence prefix. Lean proves both inverse '
              'laws and a factor-one count for each registered chain. Labeled outputs and '
              'both witness maps are compared with Python on finite inputs.',
        full_primitive_optimality=False, full_route_optimality=False,
    )]


def pseudo_boolean_components(data):
    from np.research.pseudo_boolean.routes import NAMESPACE, STEPS, generate, selected
    from np.research.pseudo_boolean.verify import PUBLIC_PROOFS
    from np.research.pseudo_boolean.verify_cardinality_one import THEOREMS

    route_path = 'results/pseudo-boolean-routes-lean.json'
    declarations = tuple(f'NPFormal.{name}' for name in PUBLIC_PROOFS)
    receipt = current_focused_receipt(route_path, declarations)
    components = []
    if receipt is not None:
        matched = checked_generated_routes(receipt, data, selected, generate, NAMESPACE)
        if matched is not None:
            routes, theorems = matched
            components.append(dict(
                id='pseudo-boolean-registered-exact-routes', evidence='kernel_checked_component',
                verification=route_path, theorems=[*declarations,*theorems],
                primitive_consumers=list(STEPS), exact_route_consumers=routes,
                applicable_contracts=['exact'],
                scope='Lean proves the witnessed clause-to-row map, mixed signed-row expansion and '
                      'reverse ILP view. Generated chains prove both inverse laws and factor one. '
                      'Finite replay checks the Python labels, emitted parameters and witness maps.',
                full_primitive_optimality=False, full_route_optimality=False,
            ))
    minimum_path = 'results/pseudo-boolean-cardinality-one-lean.json'
    if current_focused_receipt(minimum_path, THEOREMS) is not None:
        components.append(dict(
            id='exactly-one-dense-ilp-fixed-coordinates', evidence='kernel_checked_component',
            verification=minimum_path, theorems=list(THEOREMS),
            primitive_consumers=['C02', 'K25-ilp-subset-sum'], applicable_contracts=['exact'],
            scope='For an isolated exactly-one equality on n>=2 Boolean coordinates, '
                  'the target preserves the complete Boolean predicate on those labels. '
                  'Arbitrary signed dense inequalities in this class require at least '
                  'two rows, 2n nonzeros, two bits in each signed field and 4n+4 payload bits. '
                  'The actual two opposite inequalities attain all bounds jointly.',
            full_primitive_optimality=False, full_route_optimality=False,
        ))
    return components


def quadratic_components(data):
    from np.research.quadratic.routes import NAMESPACE, PRIMITIVE, generate, selected
    from np.research.quadratic.verify import BRIDGE_PROOFS, SCOPE_PROOFS

    receipt_path = 'results/quadratic-routes-lean.json'
    receipt = current_focused_receipt(receipt_path, BRIDGE_PROOFS+SCOPE_PROOFS)
    if receipt is None:
        return []
    matched = checked_generated_routes(receipt, data, selected, generate, NAMESPACE)
    if matched is None:
        return []
    routes, theorems = matched
    return [
        dict(id='quadratic-registered-exact-routes', evidence='kernel_checked_component',
             verification=receipt_path, theorems=[*BRIDGE_PROOFS,*theorems],
             primitive_consumers=[PRIMITIVE], exact_route_consumers=routes,
             applicable_contracts=['exact'],
             scope='Normalized QUBO threshold witnesses biject with all feasible Boolean ILP words. '
                   'Lean checks the registered three-row bridge, its full size vector, and the '
                   'factor-one composed witness maps. Finite replay checks Python correspondence.',
             full_primitive_optimality=False, full_route_optimality=False),
        dict(id='quadratic-independent-product-layout', evidence='kernel_checked_component',
             verification=receipt_path, theorems=[*SCOPE_PROOFS,BRIDGE_PROOFS[-1]],
             primitive_consumers=[PRIMITIVE], applicable_contracts=['exact'],
             scope='Arbitrary signed conjunction rows on each fixed pair of inputs and their '
                   'labeled output, one common field per signed data stream, and a fixed '
                   'objective row. The two attained layouts dominate all independent '
                   'block layouts in this class, including mixtures.',
             full_primitive_optimality=False, full_route_optimality=False),
    ]


def sat_ilp_components(data):
    from np.research.pseudo_boolean.sat_ilp_routes import NAMESPACE, STEPS, generate, selected
    from np.research.pseudo_boolean.verify_sat_ilp_routes import PROOFS

    path = 'results/sat-ilp-routes-lean.json'
    receipt = current_focused_receipt(path, PROOFS)
    if receipt is None:
        return []
    matched = checked_generated_routes(receipt,data,lambda catalogue: selected(data,catalogue),generate,NAMESPACE)
    if matched is None:
        return []
    routes,theorems = matched
    scope = dict(evidence='kernel_checked_component',verification=path,primitive_consumers=list(STEPS),
                 applicable_contracts=['exact'],full_primitive_optimality=False,full_route_optimality=False)
    return [
        dict(id='sat-ilp-registered-exact-routes',theorems=[*PROOFS[:-1],*theorems],
             exact_route_consumers=routes,verified_parameters=['n','m','nnz','b_A','b_rhs','integer_payload_bits','witness_bits'],
             scope='Aggregate the signed literal multiplicities on each declared coordinate, with the original '
                   'Boolean word as its unique feasible ILP word. Exact typed compositions share this adapter. '
                   'Finite replay checks both directions and the emitted matrix against Python.', **scope),
        dict(id='sat-ilp-fixed-row-fields',theorems=[PROOFS[-1]],
             scope='Simultaneous signed coefficient, RHS, and dense payload minima for storage retaining the '
                   'emitted signed rows and declared Boolean coordinates. The class fixes both integer data '
                   'streams, using one common signed width per stream.', **scope),
    ]


def hamiltonian_port_components(data):
    from np.research.hamiltonian_ports.verify import PRIMITIVES, PROOFS, RECEIPT

    if current_focused_receipt(RECEIPT, PROOFS) is None:
        return []
    available = {row['id'] for row in data['implementations']}
    common = dict(evidence='kernel_checked_component',verification=RECEIPT,
                  full_primitive_optimality=False,full_route_optimality=False)
    return [
        dict(id='hamiltonian-guarded-row-traversal',theorems=list(PROOFS[:-3]),
             primitive_consumers=[key for key in PRIMITIVES if key in available],
             applicable_contracts=['decision','exact'],
             scope='Guarded rows and clause neighborhoods imply soundness and exact tour uniqueness. An '
                   'ordering certificate supplies both inverses in the exact mode. The natural labels form '
                   'disjoint consecutive ranges with a closed vertex formula. Finite replay checks the '
                   'Python labels and cycle assembly. General adjacency and skeleton correspondence remain open.', **common),
        dict(id='hamiltonian-signed-slot-arcs',theorems=list(PROOFS[-3:]),
             primitive_consumers=[key for key in PRIMITIVES if key in available],
             applicable_contracts=['decision','exact'],lower_bounds={'mandatory_arcs':7,'optional_arcs':8},
             scope='Fixed five role labels and prescribed backward and paired-detour paths. The optional '
                   'signature also prescribes the forward bypass. The audited support attains both minima. '
                   'This cost class fixes path signatures, with connectors, alternate traversals and '
                   'whole-graph layout outside its scope.', **common),
    ]


def sat_hamiltonian_components(data):
    from np.research.hamiltonian_ports import registered_sat_ports as routes
    from np.research.hamiltonian_ports import verify_optional_fibers as optional
    from np.research.hamiltonian_ports import registered_sat_suffixes as suffixes
    from np.research.hamiltonian_ports import verify_port_sizes as sizes
    from np.research.hamiltonian_ports import verify_sat_ports as direct
    from np.research.hamiltonian_ports import verify_registered_sat_suffixes as suffix_audit
    from np.research.hamiltonian_ports.verify_registered_sat_ports import RECEIPT as ROUTE_RECEIPT

    receipt = current_focused_receipt(direct.RECEIPT,direct.PROOFS)
    if receipt is None:
        return []
    exact = receipt['replay']['exact_primitives']
    decision = receipt['replay']['decision_primitives']
    if not set(exact+decision) <= {row['id'] for row in data['implementations']}:
        return []
    common = dict(evidence='kernel_checked_component',full_primitive_optimality=False,full_route_optimality=False)
    results = [
        dict(id='sat-hamiltonian-numbered-exact',verification=direct.RECEIPT,theorems=list(direct.PROOFS),
             primitive_consumers=exact,applicable_contracts=['exact'],
             scope='Compile the exact-one tape and place the two pins first where required. The numbered '
                   'row, clause, and connector graph has both ordinary witness inverses. Small true and '
                   'false branches and canonical undirected path contraction are included. Finite replay '
                   'compares the registered Python graph and selected ordinary inverse maps.', **common),
        dict(id='sat-hamiltonian-numbered-decision',verification=direct.RECEIPT,
             theorems=['NPFormal.PortTape.clauses_decision','NPFormal.PortGraphs.decision','NPFormal.SatPorts.decision'],
             primitive_consumers=decision,applicable_contracts=['decision'],
             scope='Decision equivalence holds for optional signed detours, including empty inputs and '
                   'both graph directions. Per-assignment multiplicities are cross-checked by complete '
                   'Python enumeration. They can differ within one instance.', **common),
    ]
    if current_focused_receipt(optional.RECEIPT, optional.DECLARATIONS) is not None:
        results.append(dict(
            id='sat-hamiltonian-optional-fibers', verification=optional.RECEIPT,
            theorems=list(optional.DECLARATIONS), primitive_consumers=decision,
            applicable_contracts=['decision', 'exact', 'strict_division'],
            scope='The raw optional graph has one tour per tuple of true occurrence positions. '
                  'A unit or constant positive product on the emitted tape permits conditional '
                  'exact or tagged recovery. Pairwise exactly-one blocks admit a closed divisor. '
                  'The comparison fixes the prefix, guard layout family and suffix. The registered '
                  'decision primitives have no unconditional divisor.', **common))
    if current_focused_receipt(sizes.RECEIPT,sizes.PROOFS) is not None:
        results.append(
            dict(id='sat-hamiltonian-numbered-port-size',verification=sizes.RECEIPT,theorems=list(sizes.PROOFS),
                 primitive_consumers=exact+decision,applicable_contracts=['decision','exact'],
                 scope='The duplicate-free directed emission has closed vertex and arc counts from '
                       'source variables, clauses, and occurrences, including the pin and binary-gate '
                       'contributions to the exact-one tape. The undirected split has a separate '
                       'verified size law.', **common))
    composed = current_focused_receipt(ROUTE_RECEIPT,())
    if composed is not None:
        matched = checked_generated_routes(composed,data,lambda catalogue: routes.selected(data,catalogue),
                                           routes.generate,routes.NAMESPACE)
        if matched is not None:
            ids,theorems = matched
            results.append(
                dict(id='sat-hamiltonian-registered-exact-routes',verification=ROUTE_RECEIPT,theorems=theorems,
                     exact_route_consumers=ids,primitive_consumers=list(routes.STEPS),applicable_contracts=['exact'],
                     scope='Registered typed prefixes compose with the exact numbered directed or undirected '
                           'SAT-to-cycle constructor. Lean verifies exact counts. Python and Lean compare '
                           'the prefix CNF and every emitted arc or edge on the fixtures. Witness replay is '
                           'exhaustive within the recorded target order cap.', **common))
    comparison = [f'NPFormal.SatCycleSuffixes.{name}' for name in suffix_audit.COMPARISON]
    size_theorems = [f'NPFormal.SatCycleSuffixSizes.{name}' for name in suffix_audit.SIZES]
    suffix_receipt = current_focused_receipt(suffix_audit.RECEIPT, comparison+size_theorems)
    if suffix_receipt is not None:
        matched = checked_generated_routes(suffix_receipt,data,lambda catalogue: suffixes.selected(data,catalogue),
                                           suffixes.generate,suffixes.NAMESPACE)
        if matched is not None:
            ids,theorems = matched
            results.extend((
                dict(id='sat-cycle-registered-exact-suffixes',verification=suffix_audit.RECEIPT,
                     theorems=theorems+size_theorems,exact_route_consumers=ids,
                     primitive_consumers=list(routes.STEPS)+list(suffixes.SUFFIXES),applicable_contracts=['exact'],
                     scope='Exact numbered cycle prefixes compose with the registered rooted split, '
                           'path, specified-end path, spanning threshold and weighted tour adapters. '
                           'The undirected source carries symmetry and both TSP weight modes are included. '
                           'Closed sizes are proved at the clausal boundary and through the graph suffixes. '
                           'Full target inventories and executable inverse checks use the recorded caps.', **common),
                dict(id='sat-undirected-direct-split-dominance',verification=suffix_audit.RECEIPT,
                     theorems=comparison,primitive_consumers=['H03-sat','H06-sat','H02'],
                     applicable_contracts=['exact'],
                     scope='Among the direct H06 layout and H03 followed by H02 on the same CNF, '
                           'H06 weakly improves both vertex and edge counts. The graphs coincide on live '
                           'and false branches. For the empty true formula H06 emits three vertices '
                           'and three edges, while the split reference emits six of each.', **common),
            ))
    return results


def sat_qubo_components(data):
    from np.research.quadratic.registered_sat_qubo import NAMESPACE, STEPS, generate, selected
    from np.research.quadratic.verify_canonical_qubo import CANONICAL, DEPENDENCIES, FIELDS
    from np.research.quadratic.verify_registered_sat_qubo import BOUNDS, BRIDGES

    common = dict(evidence='kernel_checked_component', primitive_consumers=list(STEPS),
                  applicable_contracts=['exact'], full_primitive_optimality=False, full_route_optimality=False)
    result = []
    path = 'results/sat-qubo-lean.json'
    receipt = current_focused_receipt(path, BRIDGES+BOUNDS)
    if receipt is not None:
        matched = checked_generated_routes(receipt,data,lambda catalogue: selected(data,catalogue),generate,NAMESPACE)
        if matched is not None:
            routes,theorems = matched
            result.extend((
                dict(id='sat-qubo-normalized-witnesses', verification=path, theorems=[*BRIDGES,*theorems],
                     exact_route_consumers=routes, verified_parameters=['n','B','witness_bits'],
                     scope='The signed clause tape and its ordered normalized QUBO have the same energy. '
                           'Zero-budget witnesses are exactly the uniquely extended SAT witnesses, '
                           'with projection to the original input bits. Finite replay checks coefficients '
                           'and witness maps against Python.', **common),
                dict(id='sat-qubo-fixed-or-penalty-minimum', verification=path, theorems=list(BOUNDS),
                     lower_bounds={'nonconstant_monomials':6,'absolute_coefficient_sum':8,
                                   'max_absolute_coefficient':2},
                     scope='One nonnegative integer quadratic penalty over three distinct, '
                           'fixed-polarity input/output pins for the full binary OR relation. '
                           'The registered OR penalty attains all three minima in this class.', **common),
            ))
    path = 'results/sat-qubo-normalization-lean.json'
    if current_focused_receipt(path,CANONICAL+FIELDS+DEPENDENCIES) is not None:
        result.extend((
            dict(id='qubo-fixed-energy-storage-minimum', verification=path, theorems=[*CANONICAL,*FIELDS],
                 scope='For the same energy function on a fixed Boolean universe, the reduced square-free '
                       'coefficient vector is unique. Its nonzero support and quadratic row count are minimum. '
                       'The declared field widths and both payload sizes are minimum in the fixed normalized '
                       'representation with common signed coefficient width and separate constant, budget '
                       'and coordinate widths.', **common),
            dict(id='sat-qubo-binary-prefix-helper-minimum', verification=path, theorems=list(DEPENDENCIES),
                 lower_bounds={'helpers':'max(d-2,0)'},
                 scope='Ordered total gates of fan-in two whose output observation reads at most two '
                       'terminals. If the observation depends essentially on d distinct inputs, at '
                       'least max(d-2,0) gates are needed. The registered prefix attains this for '
                       'a clause with d distinct literal coordinates.', **common),
        ))
    return result


def sat_cut_components(data):
    from np.research.cuts.registered_sat_cut import NAMESPACE, STEPS, generate, selected
    from np.research.cuts.verify_registered_sat_cut import BOUNDS, BRIDGES
    from np.research.cuts.verify_sat_cut_simple import PROOFS as SIMPLE

    path = 'results/sat-cut-lean.json'
    receipt = current_focused_receipt(path, BRIDGES+BOUNDS)
    if receipt is None:
        return []
    matched = checked_generated_routes(receipt,data,lambda catalogue: selected(data,catalogue),generate,NAMESPACE)
    if matched is None:
        return []
    routes,theorems = matched
    common = dict(evidence='kernel_checked_component', verification=path, applicable_contracts=['exact'],
                  full_primitive_optimality=False, full_route_optimality=False)
    result = [
        dict(id='sat-cut-registered-witnesses', theorems=[*BRIDGES,*theorems],
             primitive_consumers=list(STEPS), exact_route_consumers=routes,
             scope='Unique extensions along the signed OR tape, normalized anchored weighted cut, '
                   'and ordered unweighted layout. Lean checks the witness maps and size formulas. '
                   'Finite replay compares Python simple graphs and labeled witnesses.', **common),
        dict(id='signed-cut-common-division', theorems=[BRIDGES[5],BRIDGES[6],BOUNDS[0]],
             primitive_consumers=list(STEPS),
             scope='The registered gcd is the largest positive common divisor of the signed edge '
                   'coefficients and threshold when at least one coefficient is active. Dividing '
                   'those integers preserves each anchored witness and gives count factor one.', **common),
        dict(id='cut-independent-clone-paths', theorems=list(BOUNDS[1:]), primitive_consumers=[],
             lower_bounds={'hard_paths_per_clone':2},
             scope='Two hard paths per replicated signed unit suffice for a uniform unique extension '
                   'in the fixed independent clone-path layout. One path can tie with a wrong clone '
                   'for either sign. The separate two-path implementation strictly decreases '
                   'vertices and edges whenever the registered layout uses more than two paths '
                   'and contains a cloned unit.', **common),
    ]
    simple = 'results/sat-cut-simple-lean.json'
    if current_focused_receipt(simple,SIMPLE) is not None:
        result.append(dict(common | {'verification':simple},id='sat-cut-simple-graphs',
                           theorems=list(SIMPLE),primitive_consumers=list(STEPS),
                           scope='All branch outputs have strictly ordered endpoints and distinct '
                                 'edge pairs for both path layouts. A zero-weight precursor emits '
                                 'the same isolated vertices and threshold for any supported path count.'))
    return result


def cut_components(data):
    from np.research.cuts.division_routes import generate as generate_guarded
    from np.research.cuts.routes import NAMESPACE, PRIMITIVE, generate, selected
    from np.research.cuts.verify import BOUND_PROOFS, BRIDGE_PROOFS
    from np.research.cuts.verify_division import PROOFS as division_proofs

    division_path = 'results/cut-odd-clique-lean.json'
    size_recovery = []
    if current_focused_receipt(division_path, division_proofs) is not None:
        size_recovery.append(dict(
            id='cut-odd-clique-strict-division', evidence='kernel_checked_component',
            verification=division_path, theorems=list(division_proofs), primitive_consumers=[],
            applicable_contracts=['strict_division'],
            scope='The guarded research adapter recognizes an odd clique and isolated vertices at '
                  'one below its maximum cut. A uniform tagged bijection recovers the source '
                  'count by dividing by r*(r+1)+1. The target attains the dense size minima '
                  'within the independent one-sided edge-block class. The atlas tracks it as '
                  'stand-alone research evidence.',
            full_primitive_optimality=False, full_route_optimality=False,
        ))
    guarded_path = 'results/cut-guarded-routes-lean.json'
    guarded = current_focused_receipt(guarded_path, ())
    if guarded is not None:
        from np.routing import route_registry

        _, _, declarations, alternatives = generate_guarded(data,route_registry())
        expected = [r | {'steps':list(r['steps'])} for r in alternatives]
        if (expected==guarded.get('conditional_routes') and
                set(declarations)<=guarded['audited_declarations'].keys()):
            size_recovery.append(dict(
                id='cut-odd-clique-guarded-routes', evidence='kernel_checked_component',
                verification=guarded_path, theorems=declarations, primitive_consumers=[],
                applicable_contracts=['strict_division'], conditional_count_routes=expected,
                scope='The odd-clique guard supplies the counted prefix. Each named continuation '
                      'uses the matching registered exact ILP suffix and preserves the single '
                      'prefix divisor. Finite replay checks the labeled target and both tag maps.',
                full_primitive_optimality=False, full_route_optimality=False,
            ))
    receipt_path = 'results/cut-routes-lean.json'
    receipt = current_focused_receipt(receipt_path, BRIDGE_PROOFS+BOUND_PROOFS)
    if receipt is None:
        return size_recovery
    matched = checked_generated_routes(receipt, data, selected, generate, NAMESPACE)
    if matched is None:
        return size_recovery
    routes, theorems = matched
    return [
        dict(id='cut-registered-exact-routes', evidence='kernel_checked_component',
             verification=receipt_path, theorems=[*BRIDGE_PROOFS,*theorems],
             primitive_consumers=[PRIMITIVE], exact_route_consumers=routes,
             applicable_contracts=['exact'],
             scope='The four-row registered Max-Cut bridge preserves anchored cuts by projection '
                   'and appending their unique edge flags. Lean checks the size formulas and '
                   'the registered route compositions. Finite replay checks Python correspondence.',
             full_primitive_optimality=False, full_route_optimality=False),
        dict(id='cut-independent-edge-layout', evidence='kernel_checked_component',
             verification=receipt_path, theorems=[*BOUND_PROOFS,BRIDGE_PROOFS[-1]],
             primitive_consumers=[PRIMITIVE], applicable_contracts=['decision','exact'],
             scope='Fixed side labels, one distinct edge flag per edge, fixed pin and threshold rows, '
                   'and arbitrary signed rows on each three-coordinate edge block. The four-row '
                   'exact and two-row one-sided decision encodings attain the size minima in '
                   'their respective classes. The decision encoding can have nonuniform fibers.',
             full_primitive_optimality=False, full_route_optimality=False),
        *size_recovery,
    ]


def maxsat_components(data):
    from np.research.maxsat.routes import NAMESPACE, STEPS, generate, selected
    from np.research.maxsat.verify import BOUNDS, BRIDGES

    receipt_path = 'results/maxsat-routes-lean.json'
    receipt = current_focused_receipt(receipt_path, BRIDGES+BOUNDS)
    if receipt is None:
        return []
    matched = checked_generated_routes(receipt, data, selected, generate, NAMESPACE)
    if matched is None:
        return []
    routes, theorems = matched
    return [
        dict(id='maxsat-registered-exact-routes', evidence='kernel_checked_component',
             verification=receipt_path, theorems=[*BRIDGES,*theorems],
             primitive_consumers=list(STEPS), exact_route_consumers=routes,
             applicable_contracts=['exact'],
             scope='SAT and 3SAT to MaxSAT and weighted partial MaxSAT retain the full clause tape '
                   'and all declared Boolean coordinates. Lean verifies the threshold or '
                   'all-hard semantics, new numeric fields, and registered route compositions. '
                   'Finite replay checks Python correspondence.',
             full_primitive_optimality=False, full_route_optimality=False),
        dict(id='maxsat-fixed-clause-tape', evidence='kernel_checked_component',
             verification=receipt_path, theorems=[*BOUNDS,*BRIDGES[-2:]],
             primitive_consumers=list(STEPS), applicable_contracts=['exact'],
             scope='For a fixed clause tape and assignment decoder, the two positive unsigned '
                   'field minimum and the weighted metadata payload minimum are attained. '
                   'A word missing exactly one raw clause certifies the registered threshold '
                   'width minimum. The multiplicity cutoff is exact, weakly reduces the field '
                   'width, and is minimum when a word misses exactly that many copies.',
             full_primitive_optimality=False, full_route_optimality=False),
    ]


def maxsat_frontier_components(data, components):
    """Only attach a suffix comparison to independently checked exact routes."""
    from np.research.maxsat import verify_clause_frontier as audit
    from np.routing import route_registry

    receipt = current_focused_receipt(audit.RECEIPT, audit.DECLARATIONS)
    if receipt is None:
        return []
    roster = list(audit.consumers(data, route_registry()))
    if roster != receipt.get('registered_consumers'):
        return []
    checked = {r for c in components if c['evidence'] == 'kernel_checked_component'
               for r in c.get('exact_route_consumers', ())}
    direct = {r for c in components if c['id'] == 'maxsat-registered-exact-routes'
              and c['evidence'] == 'kernel_checked_component' for r in c['primitive_consumers']}
    matches = [r for r in roster if r['suffix'] in direct and (not r['prefix'] or r['id'] in checked)]
    if not matches:
        return []
    cells = {(r['source'], r['target']) for r in matches}
    return [dict(
        id='maxsat-required-clause-frontier', evidence='kernel_checked_component',
        verification=audit.RECEIPT, theorems=list(audit.DECLARATIONS), primitive_consumers=[],
        registered_suffix_consumers=[r['id'] for r in matches],
        scoped_route_cells=[dict(source=s, target=t) for s,t in sorted(cells)],
        applicable_contracts=['decision', 'exact', 'strict_division'], strict_factor=2,
        scope='Fix a bijective CNF prefix and require every row. The optional minimized suffix '
              'attains joint minima for clauses, occurrences, width and numeric field sizes under '
              'mutual single-row subsumption after normalization. With critical rejecting words '
              'this extends to all equivalent CNFs on those variables. Strict competitors use '
              'independent free tags. Other prefixes, arbitrary thresholds and soft rows are outside the class.',
        relative_reference_dominance=True, full_primitive_optimality=False, full_route_optimality=False,
    )]


def terminal_port_components(data, components):
    """Track only those terminal alternatives with verified registered counterparts."""
    from np.research.hamiltonian_ports import verify_terminal as audit
    from np.routing import route_registry

    receipt = current_focused_receipt(audit.RECEIPT, audit.DECLARATIONS)
    if receipt is None:
        return []
    roster = list(audit.compiler.consumers(data, route_registry()))
    if roster != receipt.get('registered_consumers'):
        return []
    active = [c for c in components if c['evidence'] == 'kernel_checked_component']
    exact = {r for c in active for r in c.get('exact_route_consumers', ())}
    sources = {'sat-hamiltonian-numbered-exact', 'sat-cycle-registered-exact-suffixes',
               'exact-one-reverse-registered-routes'}
    steps = {key for c in active if c['id'] in sources for key in c['primitive_consumers']}
    matches = [r for r in roster if set(r['suffix']) <= steps and
               (r['id'] in exact or (not r['prefix'] and r['suffix'] == [r['id']]))]
    result = []
    for one, identifier, scope in (
        (False, 'terminal-hamiltonian-ports',
         'Use guarded numbered rows with optional detours for decision, and either pinned OR gates '
         'or short signed terminals for counting. Compare vertices and physical edges or arcs after '
         'the specified cycle and path suffixes, including spanning thresholds. For TSP compare order '
         'and integer payload separately in zero-one and positive metric mode.'),
        (True, 'terminal-exact-one-clauses',
         'Compare variables and triples under the pinned and anchor-free signed exact-one compilers. '
         'Decision uses the same witness map as the exact construction.'),
    ):
        routes = [r for r in matches if (r['target'] == audit.ONE) == one]
        if not routes:
            continue
        cells = {(r['source'], r['target']) for r in routes}
        result.append(dict(
            id=identifier, evidence='kernel_checked_component', verification=audit.RECEIPT,
            theorems=list(audit.DECLARATIONS), primitive_consumers=[],
            registered_suffix_consumers=[r['id'] for r in routes],
            scoped_route_cells=[dict(source=s, target=t) for s,t in sorted(cells)],
            applicable_contracts=['decision', 'exact', 'strict_division'], strict_factor=2,
            scope='Fix the exact CNF prefix. Compare mutual single-clause subsumption after normalization '
                  'or, with critical assignments, all equivalent conjunctions on those coordinates. '
                  'Strict recovery uses independent free bits. ' + scope,
            relative_reference_dominance=True, full_primitive_optimality=False, full_route_optimality=False,
        ))
    return result


def maxsat_outgoing_components(data):
    from np.research.maxsat import outgoing_routes as recipes
    from np.research.maxsat.verify_outgoing import BRIDGES, MINIMA, RECEIPT

    receipt = current_focused_receipt(RECEIPT, BRIDGES+MINIMA)
    if receipt is None or receipt['direct_variants'] != list(recipes.STEPS):
        return []
    matched = checked_generated_routes(receipt,data,lambda catalogue: recipes.selected(data,catalogue),
                                       recipes.generate,recipes.NAMESPACE)
    if matched is None:
        return []
    routes,theorems = matched
    common = dict(evidence='kernel_checked_component',verification=RECEIPT,
                  full_primitive_optimality=False,full_route_optimality=False)
    return [
        dict(id='maxsat-outgoing-exact',theorems=[*BRIDGES,*theorems],
             primitive_consumers=list(recipes.STEPS),exact_route_consumers=routes,applicable_contracts=['exact'],
             scope='The four registered MaxSAT compilers share functional ordered row emission '
                   'and weighted accumulation. The typed proof includes constant and inactive '
                   'branches, ordinary witness inverses, size sums and the 3-CNF width bound. '
                   'Python clause order and witness maps are checked by finite replay.', **common),
        dict(id='maxsat-free-cube-minima',theorems=list(MINIMA[:-1]),
             primitive_consumers=['K25-verifier-maxsat-sat','K25-verifier-maxsat-3sat'],
             applicable_contracts=['decision','exact','strict_division'],
             scope='A nonpositive MaxSAT threshold leaves a full Boolean cube. The registered '
                   'target attains the exact variable minimum n with no clauses. A decision-only '
                   'target can use zero variables. Strict uniform recovery requires at least n+1 '
                   'variables and the clause-free factor-two reference attains that bound. '
                   'On rejected instances the zero-variable empty-clause target attains the '
                   'one-clause lower bound.', **common),
        dict(id='maxsat-accumulator-precision',theorems=[MINIMA[-1]],primitive_consumers=list(recipes.STEPS),
             applicable_contracts=['exact'],
             scope='For an unsigned accumulator over terms whose full mass is simultaneously '
                   'realizable, representing the sum on every assignment requires the bit width '
                   'used by this accumulator. The result also applies to an independent term '
                   'interface permitting every term to be selected. Correlated terms can have '
                   'a smaller reachable maximum.', **common),
    ]


def tsp_outgoing_components(data):
    from np.research.tsp.verify_sorted_tour import DECLARATIONS, RECEIPT
    from np.research.tsp import registered_routes, verify_cycle_frontier, verify_degree_rows, verify_registered_routes
    from np.research.tsp import verify_compact_tour, verify_exact_two_minima, verify_tour_arithmetic, verify_tour_decoder

    receipt = current_focused_receipt(RECEIPT,DECLARATIONS)
    if receipt is None:
        return []
    consumers = [row['id'] for row in data['implementations'] if row['function']=='tsp_to_cnf']
    common = dict(evidence='kernel_checked_component',verification=RECEIPT,primitive_consumers=consumers,
                  applicable_contracts=['exact'],full_primitive_optimality=False,full_route_optimality=False)
    result = [
        dict(id='tsp-sorted-tour-mask',theorems=list(DECLARATIONS[:7]),
             scope='Canonical rooted tours produce distinct, sorted unordered edge masks. The '
                   'mask determines the canonical tour uniquely and its selected coefficients '
                   'sum to the cyclic traversal cost.', **common),
        dict(id='tsp-degree-two-weight-precision',theorems=list(DECLARATIONS[7:]),
             scope='Every simple symmetric degree-two mask on n vertices has n selected edges. '
                   'For positive weight width b and n at least three, the complete family of '
                   'unsigned weight tables and canonical tours attains sum n*(2^b-1). This '
                   'gives an attained lower bound for the unsigned accumulator word width.',
             lower_bounds={'unsigned_accumulator_bits':'bit_length(n*(2^b-1))'},
             upper_bounds={'unsigned_accumulator_bits':'bit_length(n*(2^b-1))'}, **common),
    ]
    base = {key:value for key,value in common.items() if key!='verification'}
    if current_focused_receipt(verify_tour_decoder.RECEIPT,verify_tour_decoder.DECLARATIONS) is not None:
        result.extend([
            dict(id='tsp-connected-mask-witnesses', theorems=list(verify_tour_decoder.WITNESSES),
                 verification=verify_tour_decoder.RECEIPT,
                 scope='Canonical budget-feasible tours and connected degree-two masks over the '
                       'lexicographic edge prefix have executable inverse maps preserving cost.', **base),
            dict(id='tsp-bounded-frontier-semantics', theorems=list(verify_tour_decoder.REACHABILITY),
                 verification=verify_tour_decoder.RECEIPT,
                 scope='On symmetric masks the synchronous frontier computes reachability in '
                       'n-1 rounds. Simple degree-two masks at orders three through five are connected.', **base),
        ])
    if current_focused_receipt(verify_tour_arithmetic.RECEIPT,verify_tour_arithmetic.DECLARATIONS) is not None:
        result.append(dict(
            id='tsp-guarded-arithmetic-suffix', theorems=list(verify_tour_arithmetic.DECLARATIONS),
            verification=verify_tour_arithmetic.RECEIPT,
            scope='A valid degree-two prefix supplies the range premise for the modular word '
                  'compiler. The exact ordered cost suffix and its dimensions are checked, '
                  'including omission when the budget admits every tour.', **base))
    if current_focused_receipt(verify_degree_rows.RECEIPT,verify_degree_rows.DECLARATIONS) is not None:
        result.append(dict(
            id='tsp-exact-degree-prefix', theorems=list(verify_degree_rows.DECLARATIONS),
            verification=verify_degree_rows.RECEIPT,
            scope='The direct rows and functional counters enforce degree two on the same '
                  'lexicographic edge bits. Replay covers both CNF widths and the automatic '
                  'switch between the two layouts.', **base))
    if current_focused_receipt(verify_exact_two_minima.RECEIPT,verify_exact_two_minima.DECLARATIONS) is not None:
        result.append(dict(
            id='tsp-exact-two-retained-port-minima', theorems=list(verify_exact_two_minima.DECLARATIONS),
            verification=verify_exact_two_minima.RECEIPT,
            scope='An isolated exactly-two raw CNF on d named inputs with no auxiliary variables. '
                  'The direct incidence row simultaneously minimizes clauses, literal occurrences and '
                  'width. Exact and decision coincide in this class and no strict multiplier '
                  'is possible on the nonempty advertised relation.',
            lower_bounds={'clauses':'d+binom(d,3)','occurrences':'d*(d-1)+3*binom(d,3)',
                          'width':'1 if d=2 else max(d-1,3)'}, **(base | {'applicable_contracts':['decision','exact']})))
    if current_focused_receipt(verify_cycle_frontier.RECEIPT,verify_cycle_frontier.DECLARATIONS) is not None:
        result.append(dict(
            id='tsp-synchronous-degree-two-round-minimum', theorems=list(verify_cycle_frontier.DECLARATIONS),
            verification=verify_cycle_frontier.RECEIPT,
            scope='For an already constrained simple degree-two mask, keep the same root, '
                  'synchronous update and final all-reachable assertion. Connected inputs need '
                  'exactly floor(n/2) rounds. Disconnected inputs fail at every round. The '
                  'registered encoders currently use n-1 rounds above the small-order cutoff.',
            lower_bounds={'synchronous_frontier_rounds':'floor(n/2)'},
            upper_bounds={'synchronous_frontier_rounds':'floor(n/2)'}, **base))
    if current_focused_receipt(verify_compact_tour.RECEIPT,verify_compact_tour.DECLARATIONS) is not None:
        result.append(dict(
            id='tsp-compact-cnf-reference', theorems=list(verify_compact_tour.DECLARATIONS),
            verification=verify_compact_tour.RECEIPT,
            scope='The Lean reference compiler uses the sharp synchronous depth and minimum '
                  'unsigned accumulator precision jointly. Both CNF widths are exact. '
                  'The replay compares all size coordinates against the registered variants.',
            **(base | {'primitive_consumers': []})))
    verification = verify_registered_routes.RECEIPT
    receipt = current_focused_receipt(verification,verify_registered_routes.BRIDGES)
    if receipt is not None:
        matched = checked_generated_routes(receipt,data,lambda catalogue: registered_routes.selected(data,catalogue),
                                           registered_routes.generate,registered_routes.NAMESPACE)
        if matched is not None:
            routes, theorems = matched
            result.append(dict(
                id='tsp-registered-exact-routes', theorems=[*verify_registered_routes.BRIDGES,*theorems],
                verification=verification, exact_route_consumers=routes,
                scope='T01 composes the degree, connectivity and integer cost checks with '
                      'the canonical tour codec. Both registered CNF widths and their typed '
                      'compositions preserve witnesses. Direct replay checks literal order, '
                      'the emitted parameters and Python witness maps.', **base))
    return result


def ranked_counted_components(data):
    from np.research import ranked_counted_routes as recipes
    from np.research.verify_ranked_counted_routes import RECEIPT
    from np.routing import route_registry

    receipt = current_focused_receipt(RECEIPT,())
    if receipt is None:
        return []
    matched = checked_generated_routes(receipt,data,lambda catalogue: recipes.selected(data,catalogue),
                                       recipes.generate,recipes.NAMESPACE)
    if matched is None:
        return []
    ids, theorems = matched
    rows = recipes.selected(data,route_registry())
    if receipt.get('factors') != {r['id']:r['count_factor'] for r in rows}:
        return []
    return [dict(
        id='ranked-registered-strict-count-routes', evidence='kernel_checked_component',
        verification=RECEIPT, theorems=theorems, uniform_count_route_consumers=ids,
        primitive_consumers=sorted({step for r in rows for step in r['steps']}),
        applicable_contracts=['strict_division'],
        scope='Exact prefixes are composed with the six-label palette orbit or the two-label '
              'NAE orbit. Each registered route has a typed uniform witness product and a '
              'constant factor trace. The replay exercises both witness directions on accepted '
              'examples and checks rejection and count recovery separately.',
        full_primitive_optimality=False,full_route_optimality=False,
    )]


def x3c_packing_components(data):
    from np.research.set_matching.verify_x3c_packing import DECLARATIONS, RECEIPT

    rows = [r for r in data['implementations'] if r['id']=='SM08' and r['source']=='x3c'
            and r['target']=='set-packing' and r['function']=='x3c_to_packing' and r['counting']=='bijective']
    if not rows or current_focused_receipt(RECEIPT,DECLARATIONS) is None:
        return []
    return [dict(
        id='x3c-packing-saturation', evidence='kernel_checked_component', verification=RECEIPT,
        theorems=list(DECLARATIONS), primitive_consumers=[r['id'] for r in rows],
        applicable_contracts=['exact'], exact_parameters_verified=True, semantic_verification=True,
        lower_bounds={'signed_threshold_bits':'signed_width(u/3)'},
        upper_bounds={'signed_threshold_bits':'signed_width(u/3)'},
        scope='Three elements per row and a universe size u divisible by three. Saturated '
              'disjoint rows have the same valid witness masks as exact covers. The signed '
              'threshold width is minimal on satisfiable inputs among copies of the fixed '
              'incidence tape that preserve the validity of every original mask.',
        full_primitive_optimality=False,full_route_optimality=False,
    )]


def shape_adapter_components(data):
    from np.research.verify_shape_adapters import DECLARATIONS, RECEIPT, SPECS

    entries = {row['id']:row for row in data['implementations']}
    if current_focused_receipt(RECEIPT,DECLARATIONS) is None:
        return []
    for identifier,(source,target,function,_) in SPECS.items():
        row = entries.get(identifier,{})
        if (row.get('source'),row.get('target'),row.get('function'),row.get('counting')) != (
                source,target,function,'bijective'):
            return []
    return [dict(
        id='shape-preserving-identities-and-inclusions', evidence='kernel_checked_component',
        verification=RECEIPT, theorems=list(DECLARATIONS), primitive_consumers=list(SPECS),
        applicable_contracts=['exact'],semantic_verification=True,
        scope='SAT and Hamiltonian identity maps keep the exact input tape and witness. Triple '
              'inclusions relax input syntax while preserving the relation and normalization '
              'pin. Normalized three-color inclusion keeps the graph, three-color palette '
              'and first-use-normalized color word.',
        full_primitive_optimality=False,full_route_optimality=False,
    )]


def list_precolor_components(data):
    from np.research.color_tables.verify_list_precolor import DECLARATIONS, RECEIPT

    entries = [r for r in data['implementations'] if r['id']=='GM03' and r['source']=='list-3-coloring'
               and r['target']=='precoloring-extension-3' and r['function']=='lists_to_precoloring'
               and r['counting']=='bijective']
    if not entries or current_focused_receipt(RECEIPT,DECLARATIONS) is None:
        return []
    return [dict(
        id='list-coloring-precoloring-anchors', evidence='kernel_checked_component',
        verification=RECEIPT, theorems=list(DECLARATIONS), primitive_consumers=[r['id'] for r in entries],
        applicable_contracts=['exact'],semantic_verification=True,
        lower_bounds={'fresh_vertices':'number of demanded forbidden colors absent from the source pins'},
        upper_bounds={'fresh_vertices':'number of demanded forbidden colors absent from the source pins'},
        scope='Keep original vertices and edges, pin singleton lists, and enforce every two-color '
              'list by an edge to a pin of the excluded color. One fresh pin per missing '
              'demanded color attains the vertex bound in this class. An empty list triggers '
              'the contradictory two-vertex precoloring.',
        full_primitive_optimality=False,full_route_optimality=False,
    )]


def steiner_components(data):
    from np.research.steiner.routes import NAMESPACE, PRIMITIVE, generate, selected
    from np.research.steiner.verify import BOUNDS, BRIDGES
    from np.research.steiner.verify_division import THEOREMS as DIVISION
    from np.research.steiner import outgoing_routes, verify_outgoing, verify_path_frontier

    receipt_path = 'results/steiner-routes-lean.json'
    receipt = current_focused_receipt(receipt_path, BRIDGES + BOUNDS)
    if receipt is None:
        return []
    matched = checked_generated_routes(receipt, data, selected, generate, NAMESPACE)
    if matched is None:
        return []
    routes, theorems = matched
    common = dict(
        evidence='kernel_checked_component', verification=receipt_path,
        primitive_consumers=[PRIMITIVE], applicable_contracts=['exact'],
        full_primitive_optimality=False, full_route_optimality=False,
    )
    result = [
        dict(id='steiner-registered-exact-routes', theorems=[*BRIDGES, *theorems],
             exact_route_consumers=routes,
             scope='Indexed Exact Cover uses the original root and incidence edge tape. The '
                   'witness map selects the complete star for each chosen row, including optional '
                   'zero-cost hooks for empty rows. The kernel checks the inverses and the typed '
                   'compositions. The cross-language replay checks the Python edge order and fields.',
             **common),
        dict(id='steiner-uniform-penalty-minimum', theorems=list(BOUNDS),
             scope='Keep the root and incidence graph, row-size root costs, budget u(c+1), '
                   'and the original edge-set witness codec. Penalty c=u suffices for every '
                   'indexed instance on a universe of size u. Every c<u permits an extra '
                   'tree on the singleton-plus-universe family. The compact choice minimizes '
                   'the unsigned weight and budget widths in this universal exact class.',
             **common),
    ]
    division_path = 'results/steiner-division-lean.json'
    if current_focused_receipt(division_path, DIVISION) is not None:
        result.append(dict(
            id='steiner-single-element-count-recovery', theorems=list(DIVISION),
            scope='For a single-element universe and d indexed singleton rows, zero incidence '
                  'cost and budget one give a uniform factor of 2^max(0,d-1). The selected '
                  'singleton incidence is forced. The other singleton incidences carry '
                  'free tags in row order. Both unsigned fields attain the one-bit minimum. '
                  'The budget is minimal on satisfiable inputs with the original root costs.',
            **(common | {'verification': division_path, 'primitive_consumers': [],
                         'applicable_contracts': ['decision', 'exact', 'strict_division']}),
        ))
    outgoing = dict(evidence='kernel_checked_component', primitive_consumers=list(outgoing_routes.STEPS),
                    applicable_contracts=['exact'],full_primitive_optimality=False,full_route_optimality=False)
    if current_focused_receipt(verify_path_frontier.RECEIPT,verify_path_frontier.DECLARATIONS) is not None:
        result.append(dict(
            id='steiner-synchronous-frontier-round-minimum', theorems=list(verify_path_frontier.DECLARATIONS),
            verification=verify_path_frontier.RECEIPT,
            scope='For the registered sparse synchronous frontier with the least active vertex as root, '
                  'valid path instances force n-1 rounds at order n. At this depth every reachable vertex '
                  'has been reached. This is a uniform depth bound for the fixed layout.',
            lower_bounds={'uniform_synchronous_frontier_rounds':'n-1'},
            upper_bounds={'uniform_synchronous_frontier_rounds':'n-1'}, **outgoing))
    out_receipt = current_focused_receipt(verify_outgoing.RECEIPT,verify_outgoing.BRIDGES)
    if out_receipt is not None:
        matched = checked_generated_routes(out_receipt,data,lambda catalogue: outgoing_routes.selected(data,catalogue),
                                           outgoing_routes.generate,outgoing_routes.NAMESPACE)
        if matched is not None:
            ids, declarations = matched
            result.append(dict(
                id='steiner-outgoing-exact-routes', theorems=[*verify_outgoing.BRIDGES,*declarations],
                verification=verify_outgoing.RECEIPT,exact_route_consumers=ids,
                scope='The actual edge-selection input order, least active root, sparse frontier, tree '
                      'census and weighted budget check share a unique extension proof. Both raw Steiner '
                      'CNF widths and their typed compositions preserve the edge-set witness count.',
                **outgoing))
    return result


def color_table_components(data):
    from np.research.color_tables.routes import NAMESPACE, STEPS, generate, selected
    from np.research.color_tables.verify import BOUNDS, BRIDGES

    receipt_path = 'results/color-table-routes-lean.json'
    receipt = current_focused_receipt(receipt_path, BOUNDS + BRIDGES)
    if receipt is None:
        return []
    matched = checked_generated_routes(receipt, data, selected, generate, NAMESPACE)
    if matched is None:
        return []
    routes, theorems = matched
    common = dict(
        evidence='kernel_checked_component', verification=receipt_path,
        primitive_consumers=list(STEPS), applicable_contracts=['exact'],
        full_primitive_optimality=False, full_route_optimality=False,
    )
    return [
        dict(id='color-table-registered-exact-routes', theorems=[*BRIDGES, *theorems],
             exact_route_consumers=routes,
             scope='List 3-Coloring and Precoloring Extension retain all labels and emit one '
                   'binary disequality table per graph edge. The typed witness map is the '
                   'identity, including empty palettes and fixed labels. The route proofs '
                   'reuse the checked binary CSP continuations.',
             **common),
        dict(id='color-table-local-minimum', theorems=list(BOUNDS),
             scope='Keep both palette declarations and preserve each edge predicate on its '
                   'own endpoint label product. Allow zero, unary, and binary scopes and '
                   'intersections of positive tables. Omit vacuous edges, encode conflicting '
                   'singletons with an empty nullary table, use one unary table for a single '
                   'fixed endpoint, and otherwise use one binary table. The construction '
                   'simultaneously minimizes table count, scope entries, tuple count, tuple '
                   'entries and payload in this class.',
             **common),
    ]


def sat_palette_components(data):
    from np.research.color_tables.registered_sat_palette import NAMESPACE, STEPS, generate, selected
    from np.research.color_tables.verify_palette_layout import LAYOUT, PHASE, EXACT_IDS, RAW_IDS
    from np.research.color_tables.verify_registered_sat_palette import BOUNDS, BRIDGES

    path = 'results/sat-palette-lean.json'
    receipt = current_focused_receipt(path, BRIDGES+BOUNDS)
    if receipt is None:
        return []
    matched = checked_generated_routes(receipt,data,lambda catalogue: selected(data,catalogue),generate,NAMESPACE)
    if matched is None:
        return []
    routes,theorems = matched
    common = dict(evidence='kernel_checked_component', verification=path,
                  full_primitive_optimality=False, full_route_optimality=False)
    result = [
        dict(id='sat-palette-registered-routes', theorems=[*BRIDGES,*theorems],
             primitive_consumers=list(STEPS), applicable_contracts=['exact'], exact_route_consumers=routes,
             scope='The SAT and 3SAT palette compilers give functional extensions through '
                   'the shared negative vertices and signed OR prefixes. Deleting unused '
                   'fixed labels preserves the witness bijection. The registered list '
                   'continuation replaces fixed labels with singleton color lists.', **common),
        dict(id='sat-palette-or-fixed-word-minimum', theorems=list(BOUNDS),
             primitive_consumers=[key for key in STEPS if key != 'GM02'],
             applicable_contracts=['decision','exact'], lower_bounds={'relation_edges':9},
             scope='An isolated OR relation on the fixed palette, three Boolean ports, '
                   'and the registered three helper labels and colors. Palette colors '
                   'and Boolean port domains are supplied externally. All nine available '
                   'disequality edges are forced even for decision with these fixed words.', **common),
    ]
    layout = 'results/sat-palette-layout-lean.json'
    evidence = current_focused_receipt(layout,LAYOUT+PHASE)
    if evidence is not None:
        result.append(dict(common | {'verification':layout},id='sat-palette-output-rail-and-trim',
                           theorems=list(LAYOUT),primitive_consumers=['GM01-sat','GM01-3sat'],
                           applicable_contracts=['decision','exact'],lower_bounds={'relation_and_output_edges':10},
                           scope='The fixed three-helper coloring block also forces ten edges when its '
                                 'output Boolean domain is part of the block. The trim keeps all '
                                 'nonpalette labels and edge endpoints in the fixed emitted graph. '
                                 'Lean checks the resulting vertex formula and the edge inventory.'))
    if (evidence is not None and evidence['exact_primitives']==list(EXACT_IDS)
            and evidence['raw_primitives']==list(RAW_IDS)):
        result.append(dict(common | {'verification':layout},id='sat-palette-color-permutations',
                           theorems=list(PHASE),primitive_consumers=[*EXACT_IDS,*RAW_IDS],
                           applicable_contracts=['exact','strict_division'], uniform_factor=6,
                           scope='The palette triangle forces a bijection between labeled colorings and '
                                 'normalized colorings paired with a permutation of the three colors. '
                                 'The raw registry variants use one common factor six.'))
    return result + sat_palette_color_routes(data,PHASE)


def sat_palette_color_routes(data, phase):
    from np.research.color_tables.palette_count_routes import EXACT, RAW, NAMESPACE, generate, selected
    from np.routing import route_registry

    path = 'results/sat-palette-count-routes-lean.json'
    receipt = current_focused_receipt(path,phase)
    if receipt is None:
        return []
    catalogue = route_registry()
    module,runner,names,count_names,ids = generate(data,catalogue)
    matched = checked_generated_routes(receipt,data,lambda catalogue: selected(data,catalogue),
                                      lambda *_: (module,runner,names,ids),NAMESPACE)
    counted = selected(data,catalogue,counted=True)
    count_declarations = [f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in count_names
                          for suffix in ('','_factor','_witnesses')]
    if (matched is None or receipt['counted_routes'] != [r['id'] for r in counted]
            or receipt['counted_steps'] != {r['id']:r['steps'] for r in counted}
            or not set(count_declarations) <= receipt['audited_declarations'].keys()):
        return []
    exact,theorems = matched
    common = dict(evidence='kernel_checked_component',verification=path,
                  full_primitive_optimality=False,full_route_optimality=False)
    return [
        dict(id='sat-palette-normalized-color-routes', theorems=[*phase,*theorems],
             primitive_consumers=list(EXACT), exact_route_consumers=exact, applicable_contracts=['exact'],
             scope='Registered exact paths end in normalized three-color outputs. The shared '
                   'palette proof fixes the first three labels, providing the canonical witness '
                   'word with both inverse maps.', **common),
        dict(id='sat-palette-labeled-color-routes', theorems=[*phase,*count_declarations],
             primitive_consumers=list(RAW), uniform_count_route_consumers=[r['id'] for r in counted],
             applicable_contracts=['strict_division'], uniform_factor=6,
             scope='Registered labeled three-color outputs use all six palette permutations. '
                   'The exact prefixes retain the source witness and the composed factor is six.', **common),
    ]


def triple_components(data):
    from np.research.triples.routes import NAMESPACE, STEPS, generate, selected
    from np.research.triples.verify import BOUNDS, BRIDGES
    from np.research.triples.verify_compact import THEOREMS as COMPACT
    from np.research.triples.verify_width import THEOREMS as WIDTH

    receipt_path = 'results/triple-routes-lean.json'
    receipt = current_focused_receipt(receipt_path, BOUNDS + BRIDGES)
    if receipt is None:
        return []
    matched = checked_generated_routes(receipt, data, selected, generate, NAMESPACE)
    if matched is None:
        return []
    routes, theorems = matched
    common = dict(
        evidence='kernel_checked_component', verification=receipt_path,
        primitive_consumers=list(STEPS), applicable_contracts=['exact'],
        full_primitive_optimality=False, full_route_optimality=False,
    )
    result = [
        dict(id='triple-registered-exact-routes', theorems=[*BRIDGES, *theorems],
             exact_route_consumers=routes,
             scope='Six signed, positive and normalized exact-one or NAE source relations '
                   'use twelve direct SAT and 3SAT adapters. The typed proof includes both '
                   'zero certificates, the normalization pin, the raw emission dimensions, '
                   'the original label codec and the registered compositions.',
             **common),
        dict(id='triple-independent-no-aux-minimum', theorems=list(BOUNDS),
             scope='An isolated independent triple over three retained labels and without '
                   'auxiliaries requires four clauses and nine occurrences for exact-one, '
                   'and two clauses and six occurrences for NAE. Both require width three. '
                   'The proof permits repeated literals and arbitrary clause widths. The '
                   'registered empty-clause branch attains the false CNF minimum.',
             **common),
    ]
    path = 'results/triple-width-lean.json'
    if current_focused_receipt(path, WIDTH) is not None:
        result.append(dict(
            id='triple-projected-width-minimum', theorems=list(WIDTH),
            scope='A CNF must have a width-three or wider clause to realize either relation on '
                  'the three retained labels. Arbitrary existential auxiliaries and all positive '
                  'uniform count factors are allowed. The standard size-three clauses attain the width.',
            **(common | {'verification': path, 'applicable_contracts': ['decision','exact','strict_division']}),
        ))
    path = 'results/triple-compact-lean.json'
    if current_focused_receipt(path, COMPACT) is not None:
        result.append(dict(
            id='triple-aliased-compact-emission', theorems=list(COMPACT),
            scope='Retain the complete witness word and use fewer clauses or literal occurrences '
                  'where signed literal ports alias. Lean checks the clause and occurrence '
                  'formulas, the width-three bound and both witness maps for the compact variant.',
            **(common | {'verification': path}),
        ))
    return result


def nae_reverse_components(data):
    from np.research.nae_reverse.routes import EXACT, NAMESPACE, RAW, generate, selected, selected_counted
    from np.research.nae_reverse.verify import BOUNDS, BRIDGES
    from np.research.nae_reverse.verify_terminal import THEOREMS as TERMINAL_THEOREMS
    from np.research.nae_reverse.width import verify as width
    from np.routing import route_registry

    components = []
    proof = current_focused_receipt(width.RECEIPT, width.DECLARATIONS)
    if (proof is not None and set(width.INPUTS) <= proof['sha256'].keys()
            and proof.get('tests_run') == 3
            and proof.get('replay') == dict(profiles=28, full_words=22872, boundary_fibers=1240, accepted=3200)
            and proof.get('four') == dict(shapes=20475, missing=19425, additive=1050)):
        components.append(dict(
            id='nae-uniform-width-bound', evidence='kernel_checked_component', verification=width.RECEIPT,
            theorems=list(width.DECLARATIONS), primitive_consumers=[*EXACT,*RAW],
            applicable_contracts=['exact','strict_division'],
            lower_bounds={'uniform_triples_for_k_at_least_three': 'k+1'},
            scope='Isolated OR on k distinct retained ports and one reference. For k at least '
                  'three any positive uniform multiplicity needs k+1 signed triples or more. '
                  'Free phase requires even multiplicity. Attainment for all widths uses a '
                  'restricted private alphabet. Ordinary Boolean helper minima above width '
                  'three remain open.',
            full_primitive_optimality=False, full_route_optimality=False,
        ))
    terminal_path = 'results/nae-terminal-lean.json'
    if current_focused_receipt(terminal_path, TERMINAL_THEOREMS) is not None:
        components.append(dict(
            id='nae-retained-or-minimum', evidence='kernel_checked_component', verification=terminal_path,
            theorems=list(TERMINAL_THEOREMS), primitive_consumers=[*EXACT,*RAW],
            applicable_contracts=['decision','exact','strict_division'],
            lower_bounds={'decision_triples':'k-1', 'decision_occurrences':'3*(k-1)',
                          'helpers_at_decision_minimum':'k-2', 'uniform_triples_for_k_at_least_three':'k'},
            scope='Isolated OR on k distinct retained labels with a pinned reference, k at least two. '
                  'The split chain attains the decision bound. At that bound each used helper occurs '
                  'twice. For k at least three, a leaf with two private-to-the-row input labels '
                  'excludes every positive uniform multiplicity at the decision bound. The separate '
                  'ternary exact theorem uses one helper.',
            full_primitive_optimality=False, full_route_optimality=False,
        ))
    receipt_path = 'results/nae-reverse-routes-lean.json'
    receipt = current_focused_receipt(receipt_path, BOUNDS + BRIDGES)
    if receipt is None:
        return components
    matched = checked_generated_routes(receipt, data, selected, generate, NAMESPACE)
    if matched is None:
        return components
    routes, theorems = matched
    counted = selected_counted(route_registry())
    if (receipt.get('counted_routes') != [r['id'] for r in counted] or
            receipt.get('counted_steps') != {r['id']: r['steps'] for r in counted}):
        return components
    common = dict(
        evidence='kernel_checked_component', verification=receipt_path,
        primitive_consumers=[*EXACT,*RAW],
        full_primitive_optimality=False, full_route_optimality=False,
    )
    return components + [
        dict(id='nae-reverse-registered-routes', theorems=[*BRIDGES,*theorems],
             exact_route_consumers=routes, uniform_count_route_consumers=[r['id'] for r in counted],
             applicable_contracts=['exact','strict_division'], strict_factor=2,
             scope='SAT and 3SAT have normalized exact and raw factor-two NAE adapters. '
                   'Lean checks both witness inverses and the complete tagged factor on '
                   'the registered compositions. One shared reference bit supplies the '
                   'raw tag, independent of the number of OR gadgets.',
             **common),
        dict(id='nae-short-terminal-emission', theorems=[*BOUNDS,*BRIDGES],
             applicable_contracts=['exact','strict_division'], strict_factor=2,
             scope='Assert the last binary disjunction directly. With no empty source clause, '
                   'the adapter saves one gate variable and three NAE triples for each '
                   'source clause with at least two occurrences. Both witness contracts '
                   'use the same compact tape. The isolated ternary terminal certificates '
                   'have their own limit on private slots.',
             **common),
    ]


def positive_nae_components(data):
    from np.research.nae_reverse.positive_routes import NAMESPACE, STEPS, generate, selected, selected_counted
    from np.research.nae_reverse.verify_anchor_minimum import THEOREMS
    from np.research.nae_reverse.verify_positive import BOUNDS, BRIDGES
    from np.routing import route_registry

    common = dict(evidence='kernel_checked_component', primitive_consumers=list(STEPS),
                  full_primitive_optimality=False, full_route_optimality=False)
    components = []
    bounds = 'results/nae-positive-anchor-lean.json'
    if current_focused_receipt(bounds, THEOREMS) is not None:
        components.append(dict(
            id='positive-nae-unique-phase-anchor', verification=bounds, theorems=list(THEOREMS),
            applicable_contracts=['exact'],
            lower_bounds={'labels':5, 'triples_in_registered_five_label_library':9, 'triples_per_label':1},
            upper_bounds={'labels':5, 'triples':9},
            scope='Simple positive triples force the five-label minimum for an opposite pair. '
                  'Lean checks the nine-row minimum in the fixed phase library and at least one row '
                  'per declared label for arbitrary unique-phase layouts with at least two labels. '
                  'The proof and exact replay for the additional small-label cases are separate.',
            **common,
        ))
    path = 'results/nae-positive-routes-lean.json'
    receipt = current_focused_receipt(path, BOUNDS + BRIDGES)
    matched = None if receipt is None else checked_generated_routes(receipt, data, selected, generate, NAMESPACE)
    if matched is None:
        return components
    counted = selected_counted(route_registry())
    if (receipt.get('counted_routes') != [r['id'] for r in counted] or
            receipt.get('counted_steps') != {r['id']: r['steps'] for r in counted}):
        return components
    exact_routes, theorems = matched
    return components + [dict(
        id='positive-nae-registered-routes', verification=path, theorems=[*BRIDGES,*BOUNDS,*theorems],
        exact_route_consumers=exact_routes, uniform_count_route_consumers=[r['id'] for r in counted],
        applicable_contracts=['exact','strict_division'], strict_factor=2,
        scope='Signed NAE cleanup, contradiction, copy and dense phase-wire branches have ordinary '
              'witness inverses. The normalized composition remains exact. The raw compositions '
              'have precisely two lifts tagged by the retained first bit.',
        **common,
    )]


def exact_one_reverse_components(data):
    from np.research.exact_one_reverse.routes import NAMESPACE, STEPS, generate, selected
    from np.research.exact_one_reverse.verify import BOUNDS, BRIDGES

    components = []
    terminal_path = 'results/exact-one-terminals-lean.json'
    terminal_theorems = ('NPFormal.ExactOneBinaryMinimum.no_private_helpers',
                         'NPFormal.ExactOneBinaryMinimum.at_least_one_triple',
                         'NPFormal.ExactOneTerminals.binary_terminal')
    if current_focused_receipt(terminal_path, terminal_theorems) is not None:
        components.append(dict(
            id='exact-one-binary-terminal-minimum', evidence='kernel_checked_component', verification=terminal_path,
            theorems=list(terminal_theorems), primitive_consumers=list(STEPS),
            applicable_contracts=['decision','exact'], lower_bounds={'triples':1,'helpers':1},
            scope='Isolated OR on two distinct retained labels in signed exact-one, with constants excluded '
                  'and repeated literals allowed. A single residual triple with one private helper attains '
                  'the decision lower bounds and gives a unique positive lift.',
            full_primitive_optimality=False, full_route_optimality=False,
        ))
    receipt_path = 'results/exact-one-reverse-routes-lean.json'
    receipt = current_focused_receipt(receipt_path, BOUNDS + BRIDGES)
    if receipt is None:
        return components
    matched = checked_generated_routes(receipt, data, selected, generate, NAMESPACE)
    if matched is None:
        return components
    routes, theorems = matched
    common = dict(
        evidence='kernel_checked_component', verification=receipt_path,
        primitive_consumers=list(STEPS), applicable_contracts=['exact'],
        full_primitive_optimality=False, full_route_optimality=False,
    )
    return components + [
        dict(id='exact-one-reverse-registered-routes', theorems=[*BRIDGES,*theorems],
             exact_route_consumers=routes,
             scope='Registered SAT and 3SAT to signed exact-one use the same anchored compiler. '
                   'Both witness inverse laws and literal-tape sizes are checked, including '
                   'empty clauses, empty formulas and unused labels.',
             **common),
        dict(id='exact-one-short-terminal-emission', theorems=[*BOUNDS,*BRIDGES],
             scope='The compact signed compiler asserts units directly and emits one counted '
                   'triple for the residual binary OR. A nonempty live tape saves a shared '
                   'two-variable header and three variables and triples per nonunit source clause. '
                   'The counted compiler and the comparison are scoped to signed output.',
             **common),
    ]


def positive_exact_one_components(data):
    from np.research.exact_one_reverse.positive_routes import NAMESPACE, STEPS, generate, selected
    from np.research.exact_one_reverse.verify_positive_index import THEOREMS as indexing
    from np.research.exact_one_reverse.verify_positive_minimum import THEOREMS as minima

    common = dict(evidence='kernel_checked_component', primitive_consumers=list(STEPS),
                  full_primitive_optimality=False, full_route_optimality=False)
    components = []
    bounds = 'results/exact-one-positive-minimum-lean.json'
    if current_focused_receipt(bounds, minima) is not None:
        components.append(dict(
            id='positive-exact-one-complement-bank-minimum', verification=bounds, theorems=list(minima),
            applicable_contracts=['decision','exact','positive_uniform'],
            lower_bounds={'reference_wires':2, 'guard_triples':'r+1'},
            upper_bounds={'reference_wires':2, 'guard_triples':'r+1'},
            scope='Independent positive guard tape for r>0 designated complement wires, retained inputs '
                  'and references whose canonical values are fixed across all input words. The guards '
                  'admit every input with its intended complements and enforce the complement relation.',
            **common,
        ))
    direct = 'results/exact-one-positive-index-lean.json'
    if current_focused_receipt(direct, indexing) is not None:
        components.append(dict(
            id='positive-exact-one-dense-layout', verification=direct, theorems=list(indexing),
            applicable_contracts=['exact'],
            scope='Dense indexed positive exact-one layout with an identity branch at zero negative labels. '
                  'The typed target, count bijection and exact piecewise variable and triple counts are checked.',
            **common,
        ))
    path = 'results/exact-one-positive-routes-lean.json'
    receipt = current_focused_receipt(path, indexing)
    matched = None if receipt is None else checked_generated_routes(receipt, data, selected, generate, NAMESPACE)
    if matched is not None:
        routes, theorems = matched
        components.append(dict(
            id='positive-exact-one-registered-routes', verification=path, theorems=[*indexing,*theorems],
            exact_route_consumers=routes, applicable_contracts=['exact'],
            scope='Count-preserving compositions of checked prefixes with the signed-to-positive exact-one '
                  'allocator. Witness words and destination tapes replay against the registered Python routes.',
            **common,
        ))
    return components


def domination_components(data):
    from np.research.dominating_set.routes import NAMESPACE, STEPS, generate, route_rows

    receipt_path = 'results/dominating-set-lean.json'
    adapters = ('NPFormal.SatDomination.reduction', 'NPFormal.SatDomination.three',
                'NPFormal.SatDomination.edge_count', 'NPFormal.DominatingCover.compact',
                'NPFormal.DominatingCover.incidences', 'NPFormal.DominatingCover.frequencies',
                'NPFormal.DominatingCover.profile')
    block = ('NPFormal.DominationBlock.order_minimum', 'NPFormal.DominationBlock.edge_minimum',
             'NPFormal.DominationBlock.diamond_size')
    receipt = current_focused_receipt(receipt_path, adapters + block)
    if receipt is None:
        return []
    matched = checked_generated_routes(receipt, data, route_rows, generate, NAMESPACE)
    if matched is None:
        return []
    routes, theorems = matched
    scope = dict(evidence='kernel_checked_component', verification=receipt_path,
                 applicable_contracts=['exact'], full_primitive_optimality=False, full_route_optimality=False)
    result = [
        dict(id='domination-registered-exact-routes', theorems=[*adapters, *theorems],
             primitive_consumers=list(STEPS), exact_route_consumers=routes,
             scope='Ordinary SAT/3SAT witnesses map to one truth vertex per variable block. '
                   'The reverse map excludes clause vertices and all private slots. '
                   'Dominating Set to Set Cover keeps the membership word and the distinct minimal '
                   'closed neighborhoods. '
                   'Lean checks the emitted size formulas and composes the exact witness maps.', **scope),
        dict(id='domination-private-block-minimum', theorems=list(block),
             primitive_consumers=['K25-dom-sat', 'K25-dom-3sat'],
             scope='The symmetric variable block has two designated truth slots and at least one '
                   'private vertex. Only the two truth slots dominate the clause-free block alone. '
                   'Four vertices and five internal edges are simultaneous minima in this class.', **scope),
    ]
    compression = ('NPFormal.MinimalCoverage.reduction', 'NPFormal.MinimalCoverage.emitted_minimum')
    compression_path = 'results/set-cover-ilp-lean.json'
    if current_focused_receipt(compression_path, compression) is not None:
        result.append(dict(
            id='domination-positive-coverage-minimum', theorems=list(compression),
            primitive_consumers=['K25-dom-cover'],
            scope='Preserve the complete closed-neighborhood coverage predicate on the original '
                  'selection labels. Keeping the distinct inclusion-minimal supports gives '
                  'minimum universe size and incidence count in this class.',
            **(scope | {'verification': compression_path}),
        ))
    return result


def mixed_radix_components(data):
    from np.research.mixed_radix import verify_lean
    from np.routing import route_registry

    receipt = current_focused_receipt(verify_lean.RECEIPT, verify_lean.DECLARATIONS)
    if receipt is None:
        return []
    routes = list(verify_lean.routes.registered_consumers(data, route_registry()))
    if routes != receipt.get('registered_consumers'):
        return []
    positional = [e for e in data['implementations'] if e['id'] in ('K25-sum-sat', 'K25-sum-3sat')]
    cells = {(r['source'], r['target']) for r in routes + positional}
    return [dict(
        id='sat-mixed-radix-suffix', evidence='kernel_checked_component', verification=verify_lean.RECEIPT,
        theorems=list(verify_lean.DECLARATIONS), primitive_consumers=[e['id'] for e in positional],
        registered_suffix_consumers=[r['id'] for r in routes],
        scoped_route_cells=[dict(source=s,target=t) for s,t in sorted(cells)],
        applicable_contracts=['decision','exact','conditional_raw_division'],
        scope='Fix the exact CNF prefix, clause order and variable choice format. Compare the '
              'registered uniform suffix with one radix and binary slack width per clause. Lean '
              'proves the carry-free radix minimum in the fixed digit format, both witness maps, '
              'polynomial payload and componentwise dominance at Subset Sum, Knapsack and positive-weight '
              'Partition for every input tape. The two-suffix frontier retains ties. Raw Partition '
              'uses the same tape and recovers the count with divisor one for empty tapes and two '
              'otherwise. The prefix comparison is conditional on retaining that exact prefix.',
        semantic_verification=True, exact_parameters_verified=True, relative_reference_dominance=True,
        full_primitive_optimality=False,full_route_optimality=False,
    )]


def ranked_choice_components():
    from np.research.ranked_choices import (
        verify_clique_frontier, verify_color_orbits, verify_coloring, verify_fifteen as audit, verify_numeric,
        verify_subset_frontier, verify_subsets,
    )

    receipt = current_focused_receipt(audit.RECEIPT,audit.DECLARATIONS)
    if receipt is None or receipt['choice_ids'] != list(audit.CHOICE_IDS) or receipt['walk_ids'] != list(audit.WALK_IDS):
        return []
    common = dict(evidence='kernel_checked_component',verification=audit.RECEIPT,
                  theorems=list(audit.DECLARATIONS),primitive_consumers=[],
                  applicable_contracts=['decision','exact','strict_division'],
                  full_primitive_optimality=False,full_route_optimality=False)
    result = [
        dict(id='ranked-choice-fifteen-cnf', **common, strict_factor=2,
             scoped_route_cells=[dict(source=s,target=t) for s in audit.CHOICE_IDS for t in ('sat','3sat')],
             scope='On tight cluster threshold sources and feasible laminar Exact Cover with '
                   'count 15*2^b, direct ordinal ranks attain both SAT frontier points and all '
                   '3SAT size minima. Strict bounds cover every integer divisor greater than one.'),
        dict(id='ranked-choice-fifteen-ilp', **common, strict_factor=2,
             scoped_route_cells=[dict(source=s,target='binary-ilp') for s in (*audit.CHOICE_IDS,*audit.WALK_IDS)],
             scope='A one-row, four-nonzero signed binary ILP attains all six size minima at '
                   'count 15*2^b and for strict count recovery. A one-bit free tag attains '
                   'the strict bound, which quantifies over every positive integer divisor '
                   'greater than one. The rank sources include the tight cluster and laminar '
                   'cover cases and the guarded count-60 walks, Hamiltonian paths/cycles and TSP.'),
    ]
    numeric = current_focused_receipt(verify_numeric.RECEIPT, verify_numeric.DECLARATIONS)
    if numeric is not None and (numeric['choice_ids'], numeric['walk_ids'], numeric['destinations']) == (
        list(audit.CHOICE_IDS), list(audit.WALK_IDS), list(verify_numeric.DESTINATIONS)
    ):
        result.append(dict(common, id='ranked-choice-fifteen-numeric', strict_factor=2,
                           verification=verify_numeric.RECEIPT, theorems=list(verify_numeric.DECLARATIONS),
                           scoped_route_cells=[dict(source=s,target=t) for s in (*audit.CHOICE_IDS,*audit.WALK_IDS)
                                               for t in verify_numeric.DESTINATIONS],
                           scope='For count 15*2^b on the guarded source profiles, Knapsack attains '
                                 'all item, field and payload minima. Subset Sum attains both size frontier '
                                 'points, with target field width one or two. The strict comparison '
                                 'allows every integer divisor greater than one.'))
    coloring = current_focused_receipt(verify_coloring.RECEIPT, verify_coloring.DECLARATIONS)
    if coloring is not None and (coloring['choice_ids'], coloring['walk_ids']) == (
        list(audit.CHOICE_IDS), list(audit.WALK_IDS)
    ):
        result.append(dict(common, id='ranked-choice-fifteen-coloring',
                           verification=verify_coloring.RECEIPT, theorems=list(verify_coloring.DECLARATIONS),
                           strict_factors=[2,3],
                           scoped_route_cells=[dict(source=s,target='3-coloring') for s in (*audit.CHOICE_IDS,*audit.WALK_IDS)],
                           scope='Labeled 3-coloring on guarded count-15*2^b sources. The empty '
                                 'graph is a minimum decision target. Exact targets are impossible at '
                                 'b=0 and have simultaneous vertex and edge minima for b>0. Strict '
                                 'minima quantify over every divisor greater than one, with attainment '
                                 'at factor two for b=0 and factor three for b>0.'))
    normalized = current_focused_receipt(verify_color_orbits.RECEIPT, verify_color_orbits.DECLARATIONS)
    if normalized is not None:
        result.append(dict(common, id='ranked-choice-fifteen-normalized-coloring',
                           verification=verify_color_orbits.RECEIPT, theorems=list(verify_color_orbits.DECLARATIONS),
                           strict_factor=3, scoped_route_cells=[],
                           scope='Normalized 3-coloring is a separate endpoint outside the selected grid. '
                                 'The palette orbit and edgeless count proofs give the exact and strict '
                                 'vertex and edge minima for count 15*2^b.'))
    subsets = current_focused_receipt(verify_subsets.RECEIPT, verify_subsets.DECLARATIONS)
    if subsets is not None and (subsets['choice_ids'], subsets['walk_ids'], subsets['destinations']) == (
        list(audit.CHOICE_IDS), list(audit.WALK_IDS), list(verify_subsets.DESTINATIONS)
    ):
        result.append(dict(common, id='ranked-choice-fifteen-subsets', strict_factor=2,
                           verification=verify_subsets.RECEIPT, theorems=list(verify_subsets.DECLARATIONS),
                           scoped_route_cells=[dict(source=s,target=t) for s in (*audit.CHOICE_IDS,*audit.WALK_IDS)
                                               for t in verify_subsets.DESTINATIONS],
                           scope='Guarded count-15*2^b sources into Clique, Independent Set and Vertex Cover. '
                                 'The order construction attains the vertex minimum over all signed '
                                 'target thresholds, including every strict divisor. The inactive layout '
                                 'attains the vertex and conflict-count minima with inactive thresholds. '
                                 'Clique conflicts are missing edges. The sparse spectrum isolates '
                                 'candidate improvements in conflict count with active thresholds.'))
    frontier = current_focused_receipt(verify_subset_frontier.RECEIPT, verify_subset_frontier.DECLARATIONS)
    if frontier is not None and (frontier['choice_ids'], frontier['walk_ids'], frontier['destinations']) == (
        list(audit.CHOICE_IDS), list(audit.WALK_IDS), list(verify_subset_frontier.DESTINATIONS)
    ):
        result.append(dict(common, id='ranked-choice-fifteen-subset-edge-frontier',
                           verification=verify_subset_frontier.RECEIPT,
                           theorems=list(verify_subset_frontier.DECLARATIONS),
                           applicable_contracts=['exact','strict_division'],
                           scoped_route_cells=[dict(source=s,target=t) for s in (*audit.CHOICE_IDS,*audit.WALK_IDS)
                                               for t in verify_subset_frontier.DESTINATIONS],
                           scope='For guarded count 15*2^b sources into Independent Set and Vertex Cover, '
                                 'the portfolio attains every vertex/physical-edge Pareto point through '
                                 'the specified vertex budget. Each emitted point is nondominated over '
                                 'all target graphs, signed thresholds and admissible divisors. The '
                                 'vertex budget controls output size and the time to find additional points.'))
    clique = current_focused_receipt(verify_clique_frontier.RECEIPT, verify_clique_frontier.DECLARATIONS)
    if clique is not None and (clique['choice_ids'], clique['walk_ids'], clique['destinations']) == (
        list(audit.CHOICE_IDS), list(audit.WALK_IDS), ['clique']
    ):
        result.append(dict(common, id='ranked-choice-fifteen-clique-edge-frontier',
                           verification=verify_clique_frontier.RECEIPT,
                           theorems=list(verify_clique_frontier.DECLARATIONS),
                           applicable_contracts=['exact','strict_division'],
                           scoped_route_cells=[dict(source=s,target='clique') for s in (*audit.CHOICE_IDS,*audit.WALK_IDS)],
                           scope='For guarded count 15*2^b sources into Clique, physical-edge comparisons '
                                 'reduce to edge-endpoint cores, minimum padding at thresholds zero and one '
                                 'and the minimum-order reference. The Lean proof quantifies over all '
                                 'signed thresholds and strict divisors and verifies both counted maps. '
                                 'The colex capacity gives exact analytic pruning and attainment. Lean '
                                 'closes the exact and strict count-15 and count-30 frontiers and the '
                                 'exact count-60 frontier. The two count-60 contracts share all '
                                 'eighteen size points and each strict witness has a binary tag. For every '
                                 'exponent, Lean proves the whole sparse prefix Pareto optimal. When a '
                                 'complete graph attains the order floor, the frontier is complete, including '
                                 '22 points at exact count 120 or strict count 60. The remaining census '
                                 'returns the size frontier within the stated vertex and edge budgets.'))
    return result


def family_exact_routes(formal):
    """Exact compositions checked in the family reports, outside individual components."""
    groups = ('numeric_route_semantics', 'graph_route_semantics', 'csp_route_semantics',
              'subset_route_semantics', 'subset_destination_route_semantics',
              'exact_cover_route_semantics', 'graph_map_route_semantics')
    return {route for name in groups if formal.get(name, {}).get('current')
            for route in formal[name]['exact_routes']}


def checked_suffix_component(data, components, audit, *, key, direct_proofs, expected_replay,
                             expected_fields, scope, family_routes=(), strict_factor=2, labelled=False,
                             expected_profiles=None):
    """Reuse audited substitutions on exact prefixes, including labelled palette endpoints.

    Match every signature and input hash, require both boundary polarities
    for each contract and intersect with the independently verified routes.
    The opt-in replacement does not change any registered primitive.
    """
    from np.routing import route_registry

    receipt = current_focused_receipt(audit.RECEIPT, audit.DECLARATIONS)
    if receipt is None or not set(audit.INPUTS) <= receipt['sha256'].keys():
        return []
    if labelled:
        roster = list(audit.routes.raw_consumers(data, route_registry()))
        profiles = receipt.get('labelled', {})
        recorded = receipt.get('raw_consumers')
        if profiles.get('normalized_inventories') != 2 * len(roster):
            return []
    else:
        roster = list(audit.routes.consumers(data, route_registry()))
        profiles = receipt.get('prefixes', {})
        recorded = receipt.get('registered_consumers')
    replay = receipt.get('replay', {})
    modes = audit.routes.CONTRACTS
    if (roster != recorded
            or any(receipt.get(k) != v for k, v in expected_fields.items())
            or any(replay.get(k) != v for k, v in expected_replay.items())
            or any(profiles.get(k) != v for k, v in (expected_profiles or {}).items())
            or profiles.get('complete_inventories') != 2 * len(modes) * len(roster)
            or any(profiles.get(mode+'_'+outcome) != len(roster) for mode in modes
                   for outcome in ('positive', 'negative'))):
        return []
    checked = [c for c in components if c['evidence'] == 'kernel_checked_component']
    route_key = 'uniform_count_route_consumers' if labelled else 'exact_route_consumers'
    registered = {r for c in checked for r in c.get(route_key, ())}
    if not labelled:
        registered.update(family_routes)
    direct = {r for c in checked if c['id'] in direct_proofs for r in c['primitive_consumers']}
    active = [r for r in roster if set(r['suffix']) <= direct and (r['id'] in registered or r['id'] in direct)]
    if not active:
        return []
    cells = sorted({(r['source'], r['target']) for r in active})
    return [dict(
        id=key, verification=audit.RECEIPT, evidence='kernel_checked_component',
        theorems=list(audit.DECLARATIONS), primitive_consumers=[],
        registered_suffix_consumers=[r['id'] for r in active],
        scoped_route_cells=[dict(source=s, target=t) for s, t in cells],
        applicable_contracts=[m for m in modes if not (labelled and m == 'exact')],
        strict_factor=strict_factor, scope=scope,
        full_primitive_optimality=False, full_route_optimality=False)]


def nae_alias_components(data, formal):
    """Distinguish B06's direct bijection from an incoming raw phase."""
    from np.research.nae_reverse.aliases import verify as audit

    shared = dict(
        direct_proofs=('positive-nae-registered-routes',),
        expected_replay=dict(profiles=479, layouts=1437, round_trips=6465),
        expected_fields=dict(tests_run=6, census=dict(profiles=479, negative=88, smaller=343,
                                                      saved_labels=613, saved_rows=985)))
    scope = ('Keep the oriented input wires, separate mixed-sign ports, five-label phase '
             'header and indexed independent tests. Compare labels, simple triples and '
             'occurrences. Allow arbitrary helpers and shared rows within the complement '
             'bank. Fix the contradiction and copy branches. ')
    direct = checked_suffix_component(
        data, formal['components'], audit, key='direct-positive-nae-aliases', **shared,
        expected_profiles=dict(decision_words=1, exact_words=1, strict_division_words=2),
        scope=scope + 'The direct raw map is bijective. Strict division requires a spare '
                      'bit on positive instances. Use a single isolated tag for that control.')
    counted = checked_suffix_component(
        data, formal['components'], audit, key='counted-positive-nae-aliases', **shared, labelled=True,
        expected_profiles=dict(decision_words=96, exact_words=48, strict_division_words=96),
        scope=scope + 'Fix the incoming conversion to signed NAE for each contract. Its '
                      'raw divisor two survives. Exact uses a different, pinned endpoint.')
    return direct + counted


def nae_fiber_components(data, formal):
    """The raw signed endpoint has even counts. The pinned control is separate."""
    from np.research.nae_reverse.fibers import verify as audit

    return checked_suffix_component(
        data, formal['components'], audit, key='signed-nae-fibers',
        direct_proofs=('nae-reverse-registered-routes',), labelled=True, strict_factor=2,
        expected_replay=dict(profiles=272, negative=4, layouts=816, round_trips=4532),
        expected_profiles=dict(decision_words=96, exact_words=48, strict_division_words=96),
        expected_fields=dict(tests_run=6, census=dict(shapes=816, missing=746, additive=70)),
        scope='Fix the incoming SAT conversion, one phase and private clause blocks. '
              'For long clauses keep the first k-3 prefix steps. Compare all signed ternary '
              'terminals with independent formal inputs and arbitrary private signals, '
              'requiring positive uniform multiplicity for counting. Minimize labels, rows '
              'and occurrences. Raw signed NAE has divisor two. The exact companion pins '
              'the reference and has a distinct target relation.')


def steiner_rank_components(data, formal):
    """Use the verified rank rule after a fixed exact prefix ending in Exact Cover."""
    from np.research.steiner.rank import verify as audit

    return checked_suffix_component(
        data, formal['components'], audit, key='rank-steiner-penalty',
        direct_proofs=('steiner-registered-exact-routes',), family_routes=family_exact_routes(formal),
        expected_replay=dict(profiles=214, negative=115, layouts=642, round_trips=688),
        expected_profiles=dict(decision_words=49, exact_words=49, strict_division_words=98),
        expected_fields=dict(tests_run=6, census=dict(profiles=214, covers=172, negative=115,
            decision_masks=39222, decision_trees=2158, decision_surplus=59,
            exact_masks=39222, exact_trees=172, smaller_on_supported=5,
            strict_division_masks=78345, strict_division_trees=344, sparse=99)),
        scope='Fix the incoming exact conversion and indexed incidence graph with row-size '
              'root weights. Reject isolated elements first. For fixed universe size and rank '
              'minimize uniform nonnegative incidence weight, budget and shared unsigned fields. '
              'Strict division allows independent tag choices with a fixed divisor per profile. '
              'An extra binary edge is necessary on profiles admitting covers.')


def cover_tile_components(data, formal):
    """Replace only X01 after an independently checked bijective prefix."""
    from np.research.exact_cover_columns.tiles import verify as audit

    return checked_suffix_component(
        data, formal['components'], audit, key='three-port-exact-cover',
        direct_proofs=('exact-cover-private-agreement',), family_routes=family_exact_routes(formal),
        expected_replay=dict(profiles=269, negative=4, layouts=807, round_trips=4332),
        expected_profiles=dict(decision_words=47, exact_words=47, strict_division_words=94),
        expected_fields=dict(tests_run=6, census=dict(shapes=1287, viable=39, fourth=6304)),
        scope='Fix the incoming 3SAT conversion, normalized clauses and paired variable rows. '
              'Use independent positive exact-cover blocks. For each ternary clause designate '
              'one element per port with at least two helper marks apiece. Extra elements have '
              'degree at least three. Minimize rows, elements and incidences simultaneously. '
              'Strict counting can use uniform local multiplicities or a detached tag. '
              'The explicit empty-clause branch uses a minimal impossible instance.')


def table_support_components(data, formal):
    """Fixed table inputs include direct same-problem calls with no registry route ID."""
    from np.research.finite_tables.support import verify as audit

    diagonal = list(audit.routes.identities(data))
    if len(diagonal) != 2:
        return []
    identities = dict(complete_inventories=12, decision_words=2, exact_words=2, strict_division_words=4)
    for mode in audit.routes.CONTRACTS:
        identities[mode+'_positive'] = identities[mode+'_negative'] = 2
    parts = checked_suffix_component(
        data, formal['components'], audit, key='semijoin-table-support',
        direct_proofs=('typed-sat-to-table-prefix', 'typed-binary-table-endpoints',
                       'typed-graph-maps-to-binary-csp', 'color-table-registered-exact-routes'),
        family_routes=family_exact_routes(formal),
        expected_replay=dict(composed=20, profiles=102, negative=22, shorter=73, round_trips=492,
                             removed_values=179, removed_tuples=227),
        expected_profiles=dict(decision_words=98, exact_words=98, strict_division_words=196),
        expected_fields=dict(tests_run=7, identity_inputs=diagonal, identities=identities,
                             census=dict(forests=8192, negative=2666, positive=5526, splices=4272)),
        scope='Fix the incoming table conversion. Keep each declared coordinate, all live values '
              'and all semijoin-supported tuples. Each constraint gets its own positive tests '
              'on subscopes, rejecting every original miss on the reduced domains. For higher '
              'arities allow constants, unary and complete scopes, or arbitrary subsets when '
              'one miss has support on every proper projection. Satisfiable binary forests need '
              'only global assignment equivalence on the original edge scopes and subsets. '
              'Minimize six counts. Strict division allows any disjoint tag with at least two solutions.')
    for part in parts:
        part['identity_inputs'] = [r['source'] for r in diagonal]
        part['scoped_route_cells'].extend(dict(source=r['source'], target=r['target']) for r in diagonal)
        part['scoped_route_cells'].sort(key=lambda row: (row['source'], row['target']))
    return parts


def clause_table_components(data, formal):
    from np.research.finite_tables.compiled import verify as audit

    return checked_suffix_component(
        data, formal['components'], audit, key='signed-clause-tables',
        direct_proofs=('typed-sat-to-table-prefix', 'typed-binary-table-endpoints'),
        family_routes=family_exact_routes(formal),
        expected_replay=dict(profiles=104, negative=5, tradeoffs=22, layouts=624,
                             round_trips=5280, tables=1062),
        expected_profiles=dict(save_variable=172, decision_words=86, exact_words=86,
                               strict_division_words=172),
        expected_fields=dict(tests_run=6, census=10761),
        scope='Fix the bijective prefix, normalized clauses and retained Boolean coordinates. '
              'Use arity cap two for binary and three for finite CSP. Short clauses permit '
              'any local helper-free conjunction. Each wider clause has one private star '
              'with arbitrary labels and allowed pairs. Compare variables, domain entries, '
              'tables, scope incidences, tuples and tuple entries. Require local OR support '
              'and strict multiplicity on all combinations of independently positive local words '
              'or a free bit. The first-true compiler uses a free bit or doubles one shortest '
              'wide clause. Registered C06 and C07 remain unchanged.')


def subset_choice_components(data, formal):
    from np.research.subset_choices import verify as audit

    return checked_suffix_component(
        data, formal['components'], audit, key='first-true-subset-choices',
        direct_proofs=('sat-to-independent-tuples', 'graph-subset-duality-semantics',
                       'independent-to-indexed-packing'), family_routes=family_exact_routes(formal),
        expected_replay=dict(profiles=97, negative=4, layouts=310, round_trips=1510, unit_layouts=19,
                             clique_inputs=113, clique_tradeoffs=7, clique_layouts=339, clique_round_trips=3375),
        expected_profiles=dict(clique_edge_first=88),
        expected_fields=dict(tests_run=11, weights=dict(cubes=9330, tight=1793, max_width=8)),
        scope='Fix the bijective prefix, normalized clauses, variable pairs and one private clique '
              'of partial assignments per clause. Compare vertex and conflict counts. Use local OR '
              'support or uniform fibers. Strict division allows internal multiplicity or a disjoint '
              'tag with two distinct maximal independent sets. A unit clone trades one vertex for '
              'one more edge relative to the free pair. Keep the existing cover and edge-incidence '
              'packing adapters. For Clique directly minimize vertices and compatibility edges. '
              'Use first true even for decision. Only a shortest block or a fully joined free pair '
              'can give a new strict cost. Fix the empty-clause branch.')


def color_path_components(data, formal):
    from np.research.color_path import verify as audit

    common = dict(
        expected_replay=dict(profiles=56, assignments=354, target_words=3894),
        expected_fields=dict(tests_run=5, census=dict(graphs=2048, valid=1, exact=1, edges=5)))
    scope = ('Hold the certified SAT prefix, first comparison literal, pin policy and shared signed '
             'input layout fixed. Choose variable phases and arbitrary independent graph cells with '
             'the specified state and input colors. Minimize vertices and edge requests before '
             'deduplication. Use the fixed contradiction branch for empty clauses. ')
    pinned = checked_suffix_component(
        data, formal['components'], audit, key='shifted-pinned-color-path',
        direct_proofs=('sat-palette-registered-routes',), family_routes=family_exact_routes(formal),
        strict_factor=3, scope=scope+'Use precoloring or the fixed singleton-list adapter. '
        'One isolated vertex attains the strict optimum with three extensions.', **common)
    palette = checked_suffix_component(
        data, formal['components'], audit, key='shifted-labelled-color-path',
        direct_proofs=('sat-palette-labeled-color-routes',), labelled=True, strict_factor=6,
        scope=scope+'Keep the leading palette triangle. Six permutations give the raw divisor. '
        'The separately tested exact companion uses normalized colors.', **common)
    return pinned + palette


def layered_map_components(data, formal):
    from np.research.layered_maps import verify as audit

    return checked_suffix_component(
        data, formal['components'], audit, key='layered-graph-maps',
        direct_proofs=('typed-csp-to-graph-maps',), family_routes=family_exact_routes(formal),
        expected_replay=dict(profiles=41, negative=12, exact_words=61, doubled_layouts=98, doubled_words=344),
        expected_fields=dict(tests_run=4, census=dict(patterns=76, rigid=13)),
        scope='Fix the bijective prefix, block order, retained candidates and all incidences. Require '
              'strict increase alone to force each layer and all locally compatible pairs on selected links. '
              'The path union the incidences minimizes both vertex and arc counts in each graph. '
              'For uniform copies within each layer, every strict layout is weakly dominated by '
              'doubling one layer. This optional compiler leaves registered primitives unchanged.')


def positive_bank_components(data, components):
    from np.research.positive_bank import verify as audit

    return checked_suffix_component(
        data, components, audit, key='positive-exact-one-polarity-bank',
        direct_proofs=('positive-exact-one-dense-layout',),
        expected_replay=dict(profiles=4455, layouts=8910, strictly_smaller=1440),
        expected_fields=dict(tests_run=4, census=dict(tried=140103, feasible=24, strict=18, exact=6, double=18)),
        scope='Fix the bijective prefix, retain one label per input with free polarity and keep all source '
              'triples after literal substitution. Each remaining negative label uses a designated complement. '
              'Minimize declared variables and triples over arbitrary positive guards working on every input, '
              'including input-dependent helpers. Strict division requires multiple lifts on each input. '
              'The opt-in compiler keeps only mixed-sign complements and uses one free tag for strict division.')


def matching_choice_components(data, components):
    from np.research.matching_choices import verify as audit

    return checked_suffix_component(
        data, components, audit, key='compact-exact-one-matching',
        direct_proofs=('exact-one-matching-witnesses', 'registered-matching-routes'),
        expected_replay=dict(profiles=4383, layouts=3*4383), expected_fields=dict(tables=8**6),
        scope='Fix the exact-one prefix, variable occurrence cycles, three private coordinates per clause '
              'and the final matching, X3C or packing adapter. Minimize part order and triples, hence '
              'also the corresponding set universe and row count. Decision omits unused variables. '
              'Counting retains one independent binary block per unused bit. Strict division requires '
              'multiple extensions on every independent one-true input or additional detached blocks. '
              'The compact compiler is opt-in. The registered SM10 construction is unchanged.')


def deletion_choice_components(data, components):
    """Reuse only an audited exact 3SAT prefix and its matching GD02 endpoint."""
    from np.research.deletion_choices import verify as audit
    from np.routing import route_registry

    receipt = current_focused_receipt(audit.RECEIPT, audit.DECLARATIONS)
    if receipt is None or not set(audit.INPUTS) <= receipt['sha256'].keys():
        return []
    roster = list(audit.routes.consumers(data, route_registry()))
    profiles = receipt.get('prefixes', {})
    small = receipt.get('boundaries', {})
    if (roster != receipt.get('registered_consumers') or profiles.get('checks') != 6 * len(roster)
            or profiles.get('complete_inventories') != 6 * len(roster)
            or small.get('complete_inventories') != 12 * small.get('inputs', -1)
            or not profiles.get('raw_nonempty') or not profiles.get('raw_empty')
            or not all(small.get(k) for k in ('decision_loss', 'factor_1', 'factor_2', 'factor_3'))
            or receipt.get('replay', {}).get('profiles') != 112
            or set(receipt.get('census', {}).get('attained', {})) != set(audit.KINDS)):
        return []
    checked = [c for c in components if c['evidence'] == 'kernel_checked_component']
    registered = {r for c in checked for r in c.get('exact_route_consumers', ())}
    direct = {r for c in checked if c['id'] in ('deletion-sat-source-routes', 'registered-deletion-compiler-routes')
              for r in c['primitive_consumers']}
    active = [r for r in roster if r['suffix'][0] in direct and (r['id'] in registered or r['id'] in direct)]
    if not active:
        return []
    cells = sorted({(r['source'], r['target']) for r in active})
    return [dict(
        id='deletion-singleton-choices', verification=audit.RECEIPT, evidence='kernel_checked_component',
        theorems=list(audit.DECLARATIONS), primitive_consumers=[],
        registered_suffix_consumers=[r['id'] for r in active],
        scoped_route_cells=[dict(source=s, target=t) for s, t in cells],
        applicable_contracts=['decision', 'exact', 'strict_division'], strict_factors=[2, 3],
        scope='Fix the bijective 3SAT prefix and tight kernel on used variables. Minimize added vertices '
              'and edges among disjoint one-deletion components with simple-cycle incidence. Decision '
              'drops unused bits. Exact realizes their full product. Strict allows any integer factor '
              'greater than one. The new suffix is opt-in. The budget coordinate is reported separately.',
        full_primitive_optimality=False, full_route_optimality=False)]


def paired_cover_components(data, components):
    """Replace only the final domination suffix of a previously checked exact route."""
    from np.research.paired_cover import verify as audit
    from np.routing import route_registry

    receipt = current_focused_receipt(audit.RECEIPT, audit.DECLARATIONS)
    if receipt is None or receipt.get('generated_sha256') != audit.program_digest():
        return []
    roster = list(audit.routes.consumers(data, route_registry()))
    replay = receipt.get('components', {})
    if (roster != receipt.get('registered_consumers')
            or receipt.get('prefixes', {}).get('inventories') != 6 * len(roster)
            or replay.get('tables') != sum(1 << (1 << n) for n in range(4))
            or replay.get('products') != 16**2 + 7**2
            or replay.get('inventories') != 4 * (replay['tables'] + replay['products'])
            or not set(audit.INPUTS) <= receipt['sha256'].keys()):
        return []
    checked = [c for c in components if c['evidence'] == 'kernel_checked_component']
    registered = {r for c in checked for r in c.get('exact_route_consumers', ())}
    direct = {r for c in checked if c['id'] == 'domination-registered-exact-routes'
              for r in c['primitive_consumers']}
    result = []
    for key, targets, scope in (
        ('paired-literal-coverage', {audit.routes.COVER, audit.routes.HITTING},
         'Use paired false/true slots with budget one per variable in total, including one independent '
         'binary variable for strict division. Minimize obligations, incidences and largest support on '
         'the fixed slots while preserving coverage before the budget. With private failures and repairs '
         'the same minima hold for arbitrary matrices equivalent only within budget, including unate tapes. '
         'Pairwise separation also bounds the number of obligations. Flexible inputs with an isolated '
         'model force 2n obligations and 4n incidences or more. Implication cycles attain both bounds. '
         'The opt-in component compiler attains all three minima within budget on products of '
         'blocks of at most three variables, unate blocks and implication cycles. Competitors may '
         'mix any slots. For a nonempty predicate one independent tag increases the row and incidence '
         'minima by one and two, respectively. An empty predicate has a single empty test.'),
        ('private-domination-frontier', {audit.routes.DOM},
         'One block per variable with two singleton truth states and a private vertex, one test vertex '
         'per clause, and simple literal wires. Decision allows extra singleton states. Exact forbids '
         'them. Strict adds a detached single-pick component with at least two choices. Minimize vertices '
         'and edges under mutual single-row implication, or equivalent CNF with critical rejecting words.'),
    ):
        active = [r for r in roster if r['target'] in targets and r['suffix'][0] in direct
                  and (r['id'] in registered or r['id'] in direct)]
        if not active:
            continue
        cells = sorted({(r['source'], r['target']) for r in active})
        result.append(dict(
            id=key, verification=audit.RECEIPT, evidence='kernel_checked_component',
            theorems=list(audit.DECLARATIONS), primitive_consumers=[],
            registered_suffix_consumers=[r['id'] for r in active],
            scoped_route_cells=[dict(source=s, target=t) for s, t in cells],
            applicable_contracts=['decision', 'exact', 'strict_division'], strict_factor=2,
            scope='Fix a bijective CNF prefix. ' + scope,
            full_primitive_optimality=False, full_route_optimality=False))
    return result


def witness_width_components(data):
    """Only attach the precise plans whose typed statements and replays were checked."""
    from np.research.witness_width import plans, verify

    try:
        rows = plans.roster(data)
    except ValueError:
        return []
    proofs = [*verify.COMMON, *(row['declaration'] for row in rows)]
    receipt = current_focused_receipt(plans.RECEIPT, proofs)
    if (receipt is None or rows != receipt.get('plans')
            or plans.digest(rows) != receipt.get('generated_sha256')
            or not set(verify.INPUTS) <= receipt['sha256'].keys()
            or receipt.get('replay', {}).get('lean_instances') != 5 * len(rows)):
        return []
    result = []
    for d, contract in enumerate(('exact', 'strict_division')):
        group = [row for row in rows if row['extra_bits'] == d]
        pairs = sorted({(row['source'], row['target']) for row in group})
        result.append(dict(
            id='witness-width-' + contract, verification=plans.RECEIPT,
            evidence='kernel_checked_component', applicable_contracts=[contract],
            theorems=[*verify.COMMON, *(row['declaration'] for row in group)],
            primitive_consumers=sorted({step for row in group for step in row['steps']
                                        if step not in plans.TAGS.values()}),
            scoped_route_cells=[dict(source=s, target=t) for s, t in pairs],
            witness_width_plans=group,
            scope='Minimum worst-case ordinary target witness bits for n source witness bits. '
                  'The lower bound admits any target with at least the required count. '
                  + ('Every strict integer divisor must be at least two on each positive input. '
                     'Free-bit plans are comparison witnesses only.' if d else
                     'The exact plans use bijections. No decision-only lower bound follows.'),
            full_primitive_optimality=False, full_route_optimality=False))
    return result


def formal_components(data):
    path=ROOT/'formal/verification.json'
    if not path.is_file():
        return dict(current=False, reason='No canonical Lean receipt',
                    components=graph_deletion_components(data) + hamiltonian_arc_components(data)
                    + hamiltonian_path_components(data) + hamiltonian_cycle_destination_components(data)
                    + fixed_hamiltonian_path_cycle_components(data) + native_hamiltonian_path_components(data)
                    + set_cover_components(data) + domination_components(data)
                    + coverage_deletion_components(data) + registered_deletion_components(data)
                    + cover_to_directed_components(data)
                    + registered_matching_components(data) + matching_ilp_components(data) + x3c_packing_components(data)
                    + clique_partition_components(data) + clique_partition_cnf_components(data)
                    + mixed_radix_components(data)
                    + raw_coloring_cnf_components(data) + normalized_color_route_components(data)
                    + hamiltonian_path_verifier_components(data)
                    + long_walk_cnf_components(data) + registered_walk_components(data) + ranked_choice_components()
                    + registered_sm10_components(data)
                    + registered_circuit_components(data)
                    + pseudo_boolean_components(data) + sat_ilp_components(data) + hamiltonian_port_components(data)
                    + sat_hamiltonian_components(data)
                    + quadratic_components(data) + sat_qubo_components(data) + sat_cut_components(data)
                    + cut_components(data) + maxsat_components(data) + maxsat_outgoing_components(data)
                    + tsp_outgoing_components(data) + ranked_counted_components(data) + shape_adapter_components(data)
                    + steiner_components(data) + color_table_components(data) + sat_palette_components(data)
                    + list_precolor_components(data)
                    + triple_components(data)
                      + nae_reverse_components(data) + positive_nae_components(data) + exact_one_reverse_components(data)
                      + positive_exact_one_components(data))
    report=json.loads(path.read_text(encoding='utf-8'))
    current=report.get('successful',False) and bool(report.get('sha256')) and all((ROOT/p).is_file() and hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==digest
        for p,digest in report.get('sha256',{}).items())
    audited=set(report.get('audited_declarations',{}))
    definitions=[
        ('exact-one-or','NPFormal.RepresentationBounds.or_exactOne_helpers',
         'NPFormal.GlobalExamples.orExactOneAllHelpers',
         ['orExactOneH0','orExactOneH1','orExactOneH2'],
         {'helper_bits':3,'constraints':3},
         ('sat_to_exact_one','cnf_to_directed_cycle','cnf_to_undirected_cycle')),
        ('exact-one-xor','NPFormal.RepresentationBounds.xor_exactOne_helpers',
         'NPFormal.GlobalExamples.xorExactOneAllHelpers',
         ['xorExactOneH0','xorExactOneH1','xorExactOneH2'],
         {'helper_bits':3,'constraints':3},()),
        ('anchored-nae-xor','NPFormal.RepresentationBounds.xor_nae_helpers',
         'NPFormal.GlobalExamples.xorNAEAllHelpers',
         ['xorNAEH1','xorNAEH2'],
         {'private_bits_including_reference':3,'constraints':8},()),
    ]
    components=[]
    for name,helpers,constraints,excluded,bounds,functions in definitions:
        required=[helpers,constraints]+['NPFormal.RepresentationExamples.'+p+'Infeasible' for p in excluded]
        components.append(dict(id=name,
            evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
            lean_theorems=required,lower_bounds=bounds,
            applicable_contracts=['decision','exact','positive_uniform'],
            primitive_consumers=[entry['id'] for entry in data['implementations'] if entry['function'] in functions],
            scope='Retained three-bit OR/XOR ports, signed triples, explicit decoder and declared slots. NAE reference is fixed false in its counted domain. Variable and constraint lower bounds have their own typed interfaces.',
            full_primitive_optimality=False,full_route_optimality=False,
            strict_division_helper_minimum_proved=False))
    or4_proofs=['NPFormal.WidthObstruction.positive_helpers','NPFormal.WidthObstruction.strict_division_helpers',
        'NPFormal.OR4Bounds.minimum_helpers','NPFormal.OR4Bounds.minimum_strict_helpers',
        'NPFormal.OR4Bounds.exact_uniform','NPFormal.OR4Bounds.strict_uniform',
        'NPFormal.OR4CoreBounds.decision_size_optimum','NPFormal.OR4CoreBounds.decision_valid',
        'NPFormal.OR4CoreBounds.decision_parameters','NPFormal.OR4CoreBounds.uniform_small_core',
        'NPFormal.MinimalCores.extract','NPFormal.MinimalCores.no_autarky',
        'NPFormal.FiniteCores.check_correct','NPFormal.FiniteCores.minimize_correct',
        'NPFormal.RetainedCores.literal_budget','NPFormal.RetainedCores.or4_three_core_helpers',
        'NPFormal.RetainedCores.finite_core_correct','NPFormal.MonotoneFibers.shared_world',
        'NPFormal.UniformPorts.no_uniform','NPFormal.OR4CoreGeometry.almost_full',
        'NPFormal.OR4CoreBounds.uniform_core_proper','NPFormal.OR4CoreBounds.uniform_three_core_shape',
        'NPFormal.OR4CoreBounds.uniform_clause_minimum','NPFormal.PrivateUnit.fiberEquiv',
        'NPFormal.PrivateUnit.count_factor','NPFormal.UnitElimination.clause_partition',
        'NPFormal.UnitElimination.occurrence_partition','NPFormal.UnitElimination.exact_width',
        'NPFormal.CoreCapacity.retained_helpers_two',
        'NPFormal.LayoutCosts.sublist_slack','NPFormal.OR4Occurrence.uniform_occurrence_minimum',
        'NPFormal.OR4Occurrence.exact_size_optimum','NPFormal.OR4Occurrence.strict_size_optimum',
        'NPFormal.OR4Witnesses.exactWitnesses','NPFormal.OR4Witnesses.strictWitnesses']
    components.append(dict(id='or4-projection-helpers',
        evidence='kernel_checked_component' if current and set(or4_proofs)<=audited else 'evidence_needs_refresh',
        lean_theorems=or4_proofs,lower_bounds={'positive_uniform_private_bits':1,'strict_uniform_private_bits':2,
            'positive_uniform_clauses':4,'positive_uniform_occurrences':10,
            'decision':[5,2,6],'exact':[5,4,10],'strict_uniform':[6,4,10]},
        upper_bounds={'exact':[5,4,10],'strict_uniform':[6,4,10]},
        parameter_order=['declared_variables','clauses','literal_occurrences'],
        applicable_contracts=['decision','exact','positive_uniform'],
        primitive_consumers=[entry['id'] for entry in data['implementations'] if entry['function']=='cnf_to_3cnf'],
        scope='Four independent retained OR input ports, width-at-most-three raw CNF, declared private bits and projection counting. Complete simultaneous decision (5,2,6), exact (5,4,10) and strict uniform (6,4,10), attained at factor two, minima are proved over every helper count and positive uniform factor. Both actual typed exact/strict witness maps and inverse laws are proved. Core capacity, weighted sublist slack and counted private-unit reconstruction close the occurrence bound. Independent compiler transport is a separate scoped component; arbitrary encodings remain separate.',
        full_primitive_optimality=False,full_route_optimality=False,decision_size_optimal=True,
        exact_clause_optimal=True,strict_uniform_clause_optimal=True,
        exact_size_optimal=True,strict_uniform_size_optimal=True,occurrence_coordinate_optimal=True,
        strict_division_helper_minimum_proved=bool(current and set(or4_proofs)<=audited)))
    layout_proofs=['NPFormal.PrivateLayout.private_index_injective','NPFormal.PrivateLayout.emit_semantics',
        'NPFormal.PrivateLayout.modelsEquiv','NPFormal.PrivateLayout.uniform','NPFormal.PrivateLayout.decision',
        'NPFormal.PrivateLayout.emit_clauses','NPFormal.PrivateLayout.emit_occurrences',
        'NPFormal.FlatPadding.witnesses','NPFormal.FlatPadding.count_factor',
        'NPFormal.OR4Compiler.exact_parameters','NPFormal.OR4Compiler.strictWitnesses',
        'NPFormal.OR4Compiler.strict_count','NPFormal.OR4Compiler.strict_parameters',
        'NPFormal.OR4Compiler.decision_semantics','NPFormal.OR4Compiler.decision_compiler_parameters',
        'NPFormal.OR4Compiler.competitor_parameters','NPFormal.OR4Compiler.uniform_lower',
        'NPFormal.OR4Compiler.decision_lower','NPFormal.OR4Compiler.strict_helper_lower',
        'NPFormal.OR4Compiler.exact_optimal_in_class','NPFormal.OR4Compiler.strict_optimal_in_class']
    components.append(dict(id='or4-independent-compiler-layout',
        evidence='kernel_checked_component' if current and set(layout_proofs)<=audited else 'evidence_needs_refresh',
        lean_theorems=layout_proofs,
        lower_bounds={'decision':['n+m','2*m','6*m'],'exact':['n+m','4*m','10*m'],
            'strict_uniform':['n+m+1','4*m','10*m']},
        upper_bounds={'decision':['n+m','2*m','6*m'],'exact':['n+m','4*m','10*m'],
            'strict_uniform':['n+m+1','4*m','10*m']},
        parameter_order=['declared_variables','clauses','literal_occurrences'],
        applicable_contracts=['decision','exact','positive_uniform'],
        primitive_consumers=[entry['id'] for entry in data['implementations'] if entry['function']=='cnf_to_3cnf'],
        scope='Every n,m with m raw four-port clause replacements. Each template must realize its contract on all sixteen independent boundary values before signed source wiring. Helpers are private and emitted rows/occurrences are retained. Exact output is the concrete forward-ID compiler. Strict competitors have factor 2^r*product(q_i), with r global unused bits; one global bit attains strict bounds. Port aliasing preserves raw slot costs. Cross-clause sharing, simplification, arbitrary witness recoding, recursive/isolated layouts and machine runtime are outside this class.',
        full_primitive_optimality=False,full_route_optimality=False,
        independent_template_optimality=True,
        strict_division_helper_minimum_proved=bool(current and set(layout_proofs)<=audited),
        strict_padding_dominated_by_exact=True))
    or4_isolated_proofs=['NPFormal.OR4Optimality.size_optimum','NPFormal.OR4Optimality.strict_size_optimum',
        'NPFormal.OR4Optimality.actual_count','NPFormal.OR4Optimality.actual_strict_count',
        'NPFormal.OR4Optimality.codec_semantics','NPFormal.OR4Optimality.decision_correct',
        'NPFormal.OR4Optimality.decision_parameters','NPFormal.UnitElimination.modelEquiv',
        'NPFormal.OR4Optimality.actualEquivalence','NPFormal.OR4Optimality.actualStrictEquivalence',
        'NPFormal.UnitElimination.count_factor','NPFormal.CNFCubes.falsifier_cube']
    components.append(dict(id='isolated-or4-simultaneous-size',
        evidence='kernel_checked_component' if current and set(or4_isolated_proofs)<=audited else 'evidence_needs_refresh',
        lean_theorems=or4_isolated_proofs,
        lower_bounds={'decision':[0,0,0],'exact':[5,3,6],'strict_uniform':[6,3,6]},
        parameter_order=['declared_variables','clauses','literal_occurrences'],
        applicable_contracts=['decision','exact','positive_uniform'],primitive_consumers=[],
        scope='Isolated known-satisfiable OR4, arbitrary witness recoding, width-at-most-three target CNF. Clause/occurrence bounds allow every positive integer multiplier and arbitrary unused variables. Matching exact and factor-two constructions attain all coordinates simultaneously. Decision elimination has one target model and is not count preserving. The guarded whole-instance compiler remains unrefined and unadmitted.',
        full_primitive_optimality=False,full_route_optimality=False,strict_division_helper_minimum_proved=False,
        variable_coordinate_optimal=True,clause_coordinate_optimal=True,occurrence_coordinate_optimal=True))
    or5_proofs=['NPFormal.CNFDensity.gap','NPFormal.IsolatedOR5.variable_optimum',
        'NPFormal.IsolatedOR5.strict_variable_optimum','NPFormal.IsolatedOR5.vectorEquivalence',
        'NPFormal.IsolatedOR5.rows_semantics','NPFormal.IsolatedOR5.actual_count',
        'NPFormal.IsolatedOR5.actual_strict_count','NPFormal.ThreeClauseSpectrum.excludes_positive_multiple_31',
        'NPFormal.ThreeClauseSpectrum.unused_bits_obstruction','NPFormal.OR5Optimality.clause_minimum',
        'NPFormal.OR5Optimality.clause_optimum','NPFormal.OR5Optimality.occurrence_lower',
        'NPFormal.OR5Optimality.unit_occurrence_lower','NPFormal.OR5Optimality.actualEquivalence',
        'NPFormal.OR5Optimality.actualStrictEquivalence','NPFormal.ClauseSignatures.count_signature',
        'NPFormal.ClauseCompatibility.triple_flag','NPFormal.UnitElimination.occurrences_from_clauses',
        'NPFormal.OR5Optimality.four_binary_exclusion','NPFormal.OR5Optimality.occurrence_minimum',
        'NPFormal.OR5Optimality.size_optimum','NPFormal.OR5Optimality.strict_size_optimum',
        'NPFormal.OR5Optimality.decision_correct','NPFormal.FourBinaryClauses.impossible',
        'NPFormal.CNFComponentBounds.split_impossible','NPFormal.CNFDisjoint.count_product',
        'NPFormal.FourSetCuts.disconnected','NPFormal.UnitElimination.occurrences_strict_from_binary']
    components.append(dict(id='isolated-or5-variable-coordinate',
        evidence='kernel_checked_component' if current and set(or5_proofs)<=audited else 'evidence_needs_refresh',
        lean_theorems=or5_proofs,lower_bounds={'exact_variables':6,'strict_uniform_variables':7,
            'clauses':4,'occurrences':9,'occurrences_with_a_unit':9,
            'decision':[0,0,0],'exact':[6,4,9],'strict_uniform':[7,4,9]},
        applicable_contracts=['decision','exact','positive_uniform'],primitive_consumers=[],
        scope='Isolated known-satisfiable OR5 with arbitrary witness recoding into width-at-most-three CNF. Complete simultaneous exact and strict-division minima cover arbitrary raw targets and all positive integer count factors. Matching exact and factor-two constructions, both ordinary typed witness maps and decision-only empty-target correctness are proved. A prime-divisor component product and symbolic four-set cut theorem close the four-binary exclusion and nine-occurrence minimum. Guarded whole-instance compilation remains separate.',
        full_primitive_optimality=False,full_route_optimality=False,strict_division_helper_minimum_proved=False,
        variable_coordinate_optimal=True,clause_coordinate_optimal=True,occurrence_coordinate_optimal=True))
    family_proofs=['NPFormal.CNFDensity.mersenne_variables','NPFormal.CNFDensity.strict_mersenne_variables',
        'NPFormal.CNFDensity.positive_mersenne_variables','NPFormal.ORFamily.source_count',
        'NPFormal.ORFamily.evenIndex','NPFormal.ORFamily.doubling_variables_closed',
        'NPFormal.IsolatedOR6.variable_optimum','NPFormal.IsolatedOR6.strict_variable_optimum',
        'NPFormal.SupportCompression.count_factor','NPFormal.SupportCompression.mersenne_support',
        'NPFormal.SupportCompression.mersenne_sizes','NPFormal.IsolatedOR6.size_optimum','NPFormal.IsolatedOR6.strict_size_optimum']
    components.append(dict(id='isolated-or-family-variable-bounds',
        evidence='kernel_checked_component' if current and set(family_proofs)<=audited else 'evidence_needs_refresh',
        lean_theorems=family_proofs,lower_bounds={'source_arity_minimum':4,'target_width':3,'exact_variables':'k+1','strict_uniform_variables':'k+2','literal_occurrences':'k+1','clause_slots':'3M>=k+1'},
        applicable_contracts=['exact','positive_uniform'],primitive_consumers=[],
        scope='An isolated OR-k has 2^k-1 full bit-vector models. The lower bounds allow arbitrary width-three target CNFs and integer factors. Used-variable compression proves general occurrence/clause bounds and complete OR6 exact/strict size minima. The even-rank induction is proved; the concrete recursive CNF layout is tested. Attainment is not asserted for every k.',
        full_primitive_optimality=False,full_route_optimality=False,strict_division_helper_minimum_proved=False,
        universal_attainment=False,matching_case_arities=[4,5,6],simultaneous_size_optimal_arities=[4,5,6]))
    recurrence_proofs=['NPFormal.ORRecurrence.all_arity_sizes','NPFormal.ORRecurrence.forest_sizes',
        'NPFormal.ORRecurrence.clauses_bound','NPFormal.ModelSuccessor.count','NPFormal.ModelSuccessor.cnfEquivalence',
        'NPFormal.ModelSuccessor.rows_parameters','NPFormal.ModelSuccessor.rows_binary']
    components.append(dict(id='or-family-all-arity-recurrence',
        evidence='kernel_checked_component' if current and set(recurrence_proofs)<=audited else 'evidence_needs_refresh',
        lean_theorems=recurrence_proofs,lower_bounds={},
        upper_bounds={'variables':'k+floor(log2(k))+popcount(k)-2','clauses':'N-R','occurrences':'2M','width':2},
        applicable_contracts=['exact'],primitive_consumers=[],
        scope='Positive isolated OR arities. General recurrence/depth costs and actual typed successor CNF/model semantics are proved. Complete recursive product/star assembly and Python isolation/rank refinement remain open. These are upper bounds, not universal optima.',
        full_primitive_optimality=False,full_route_optimality=False,strict_division_helper_minimum_proved=False,
        universal_attainment=False))
    hamiltonian_proofs=['NPFormal.PermutationMatrix.witnesses','NPFormal.PermutationMatrix.oneRows_semantics',
        'NPFormal.PermutationMatrix.interleaved_semantics','NPFormal.FiniteCNF.reindexWitnesses',
        'NPFormal.FiniteCNF.formulaWitnesses','NPFormal.HamiltonianMatrix.adjacency_matrix',
        'NPFormal.HamiltonianMatrix.orientation_matrix','NPFormal.HamiltonianMatrix.matrixWitnesses',
        'NPFormal.HamiltonianEncoding.reduction','NPFormal.HamiltonianEncoding.threeReduction',
        'NPFormal.HamiltonianEncoding.count_eq','NPFormal.HamiltonianEncoding.small_source',
        'NPFormal.HamiltonianEncoding.false_target','NPFormal.FinitePairCounts.pairs_length',
        'NPFormal.HamiltonianBounds.descending_length','NPFormal.HamiltonianBounds.forbidden_arcs',
        'NPFormal.HamiltonianBounds.large_parameters','NPFormal.HamiltonianBounds.prefix_helpers',
        'NPFormal.HamiltonianBounds.rows_width','NPFormal.HamiltonianBounds.three_parameters']
    components.append(dict(id='hamiltonian-position-matrix-semantics',
        evidence='kernel_checked_component' if current and set(hamiltonian_proofs)<=audited else 'evidence_needs_refresh',
        lean_theorems=hamiltonian_proofs,lower_bounds={},
        upper_bounds={'variables':'n*n+E','clauses':'2*n+2*n*P+n*Q+1+O+3*E',
            'occurrences':'2*n*n+4*n*P+2*n*Q+1+2*O+6*E'},
        parameter_definitions={'P':'n*(n-1)/2','Q':'n*(n-1)-A',
            'O':'0 if directed else (n-1)*(n-2)/2','E':'2*n*max(n-3,0) if width_three else 0',
            'A':'number of directed nonloop arcs in the adjacency table'},
        small_graph_parameters=[0,1,0],applicable_contracts=['exact'],
        primitive_consumers=[entry['id'] for entry in data['implementations']
            if entry['function']=='cycle_to_cnf' and entry['counting']=='bijective'],
        scope='Rooted directed cycles with n>=2; rooted reversal-canonical undirected cycles with n>=3. The smaller cases emit a zero-variable empty-clause false target. Both ordinary SAT and exact prefix 3-CNF targets, every full target witness, both inverse laws and finite count equality are proved. Exact output parameter formulas include nonarcs, pair exclusions, root, orientation and prefix gates. Python emits clauses inline; proof composition does not require an intermediate runtime instance. Optional unrooted/noncanonical variants, cycle splitting, machine runtime and size optimality remain separate.',
        semantic_verification=True,exact_parameters_verified=True,optimality_proved=False,
        full_primitive_optimality=False,full_route_optimality=False,strict_division_helper_minimum_proved=False))
    orbit_proofs=['NPFormal.CyclicPositions.shift','NPFormal.CyclicPositions.opposite',
        'NPFormal.InvolutionNormalization.witnesses','NPFormal.TraversalSymmetry.reversal',
        'NPFormal.TraversalSymmetry.rotation','NPFormal.TraversalSymmetry.dihedral',
        'NPFormal.PermutationMatrix.constrainedWitnesses','NPFormal.FiniteCNF.matrixToSAT',
        'NPFormal.HamiltonianEncoding.sourceWitnesses','NPFormal.HamiltonianVariants.countedTraversals',
        'NPFormal.HamiltonianVariants.reduction','NPFormal.HamiltonianVariants.threeReduction',
        'NPFormal.HamiltonianVariants.three_factor','NPFormal.HamiltonianVariants.large_parameters',
        'NPFormal.HamiltonianVariants.prefix_helpers','NPFormal.HamiltonianVariants.three_parameters',
        'NPFormal.HamiltonianVariants.recover_count']
    from np.counting_contracts import factor_contract
    def admitted(entries):
        return bool(entries) and all(e.get('counting') == 'constant_factor'
            and e.get('uniform_fiber_proved') is True and e.get('tagged_witnesses') is True
            and e.get('runtime_tagged_inverse_tests') is True
            and factor_contract(e) is not None for e in entries)
    orbit_entries = [e for e in data['implementations'] if e['function']=='cycle_to_cnf' and
        (not e.get('options',{}).get('root',True) or
         e['source']=='undirected-hamiltonian-cycle' and not e.get('options',{}).get('canonical_orientation',True))]
    components.append(dict(id='hamiltonian-matrix-orbit-counts',
        evidence='kernel_checked_component' if current and set(orbit_proofs)<=audited else 'evidence_needs_refresh',
        lean_theorems=orbit_proofs,lower_bounds={},
        upper_bounds={'variables':'n*n+E','clauses':'2*n+2*n*P+n*Q+R+3*E',
            'occurrences':'2*n*n+4*n*P+2*n*Q+R+6*E'},
        parameter_definitions={'P':'n*(n-1)/2','Q':'n*(n-1)-A','R':'1 if rooted else 0',
            'E':'2*n*max(n-3,0) if width_three else 0'},
        factors={'directed_rooted':1,'directed_unrooted':'n','undirected_rooted':2,
            'undirected_unrooted':'2*n','small_graph_shortcut':1},
        applicable_contracts=['exact','positive_uniform'],
        primitive_consumers=[e['id'] for e in orbit_entries],
        scope='All rooted/unrooted position encodings without undirected orientation clauses. Directed source orientations are retained; undirected adjacency must be symmetric and source cycles canonical. Structural rotation/reversal tags reconstruct every target model in SAT and 3-CNF. Minimum-size false targets have factor one. Positive strict cases are smaller than the same-source canonical matrix comparator. Whitelisted source-factor programs and explicit runtime tag codecs are admitted; no graph-size optimum follows.',
        semantic_verification=True,exact_parameters_verified=True,source_computable_factor_proved=True,
        registry_count_recovery_upgrade_pending=not admitted(orbit_entries),
        runtime_tagged_witnesses=admitted(orbit_entries),optimality_proved=False,
        full_primitive_optimality=False,full_route_optimality=False,strict_division_helper_minimum_proved=False))
    bidirected_proofs=['NPFormal.FiniteGraphCounts.arcWitnesses','NPFormal.FiniteGraphCounts.doubled',
        'NPFormal.FiniteGraphCounts.retained_vertices','NPFormal.BidirectedHamiltonian.reduction',
        'NPFormal.BidirectedHamiltonian.parameters','NPFormal.BidirectedHamiltonian.vertex_optimum',
        'NPFormal.BidirectedHamiltonian.recover_count']
    bidirected_entries = [e for e in data['implementations'] if e['function']=='undirected_to_directed']
    components.append(dict(id='bidirected-hamiltonian-count-and-vertices',
        evidence='kernel_checked_component' if current and set(bidirected_proofs)<=audited else 'evidence_needs_refresh',
        lean_theorems=bidirected_proofs,lower_bounds={'retained_vertices':'n'},
        upper_bounds={'vertices':'n','arcs':'2*m'},small_graph_parameters=[0,0],count_factor=2,
        applicable_contracts=['positive_uniform'],
        primitive_consumers=[e['id'] for e in bidirected_entries],
        scope='Symmetric nonloop edge relation; native canonical undirected source and rooted directed target. For n>=3, bidirection keeps n vertices and doubles m edges into arcs; each source cycle has exactly two tagged target orientations. Smaller graphs map to the empty directed graph. Vertex-coordinate optimality assumes an explicit injective retention map from all source vertices. No edge-coordinate, unrestricted reduction or exact-count alternative optimum is claimed.',
        vertex_coordinate_optimal=True,edge_coordinate_optimal=False,
        registry_count_recovery_upgrade_pending=not admitted(bidirected_entries),
        runtime_tagged_witnesses=admitted(bidirected_entries),
        full_primitive_optimality=False,full_route_optimality=False,strict_division_helper_minimum_proved=False))
    split_proofs=['NPFormal.TraversalNeighbors.degree_two','NPFormal.TraversalNeighbors.forced_forward',
        'NPFormal.SplitPathGraph.expanded_traversal','NPFormal.SplitPathGraph.expanded_rooted',
        'NPFormal.SplitPathGraph.expanded_oriented','NPFormal.SplitPathContraction.root_block',
        'NPFormal.SplitPathContraction.follow_block','NPFormal.SplitPathContraction.all_blocks',
        'NPFormal.SplitPathContraction.contracted','NPFormal.SplitPathContraction.reconstructed',
        'NPFormal.SplitPathContraction.contracted_expansion','NPFormal.SplitPathContraction.contracted_traversal',
        'NPFormal.DirectedSplit.reduction','NPFormal.DirectedSplit.vertices','NPFormal.DirectedSplit.count_eq',
        'NPFormal.TemplateCostBounds.split_parameters','NPFormal.TemplateCostBounds.small_parameters']
    split_entries=[e['id'] for e in data['implementations'] if e['function']=='directed_to_undirected']
    components.append(dict(id='directed-hamiltonian-split-semantics',
        evidence='kernel_checked_component' if current and set(split_proofs)<=audited else 'evidence_needs_refresh',
        lean_theorems=split_proofs,lower_bounds={},upper_bounds={'vertices':'3*n','edges':'2*n+m'},
        python_edge_formula='2*n+m',edge_parameters_verified=True,vertex_parameters_verified=True,
        semantic_verification=True,exact_parameters_verified=True,small_graph_parameters=[0,0],
        applicable_contracts=['exact'],primitive_consumers=split_entries,
        scope='Rooted directed source cycles, rooted reversal-canonical undirected targets, the actual three-port path and source arc wiring. Every ordinary target traversal is contracted, using generic predecessor/degree-two forcing and induction over blocks. Both ordinary witness inverses, exact counts, all large/small destination parameters and the n<2 empty shortcut are proved. Machine runtime and unrestricted optimality remain separate.',
        full_primitive_optimality=False,full_route_optimality=False,strict_division_helper_minimum_proved=False))
    template_proofs=['NPFormal.TwoPortObstruction.two_cycle_positive','NPFormal.TwoPortObstruction.unlinked_negative',
        'NPFormal.TwoPortObstruction.star_negative','NPFormal.TwoPortObstruction.linked_positive',
        'NPFormal.TwoPortObstruction.no_decision','NPFormal.TwoPortObstruction.no_exact',
        'NPFormal.TwoPortObstruction.no_uniform','NPFormal.TwoPortObstruction.two_vertex_signature',
        'NPFormal.UniformCycleTemplate.two_graphs_equal','NPFormal.UniformCycleTemplate.size_lower_bound',
        'NPFormal.UniformCycleTemplate.three_graphs_equal','NPFormal.UniformCycleTemplate.three_correct',
        'NPFormal.UniformCycleTemplate.vertex_optimum','NPFormal.TemplateCostBounds.internal_edge_minimum',
        'NPFormal.TemplateCostBounds.simultaneous_optimum']
    components.append(dict(id='uniform-cycle-template-size',
        evidence='kernel_checked_component' if current and set(template_proofs)<=audited else 'evidence_needs_refresh',
        lean_theorems=template_proofs,lower_bounds={'vertices':'3*n','edges':'2*n+m','vertices_per_copy':3,'internal_edges_per_copy':2},
        upper_bounds={'vertices':'3*n','edges':'2*n+m','vertices_per_copy':3,'internal_edges_per_copy':2},
        applicable_contracts=['decision','exact','positive_uniform'],primitive_consumers=split_entries,
        scope='Identical simple undirected copies with k>=2 vertices, designated ports 0 and k-1, and exactly out(u)--in(v) external edges for source arcs. No global vertices, extra wiring, shared copies or instance-dependent templates. Correctness must hold for all source digraphs of order at least two. Both two-vertex tables fail decision equivalence. A nonport vertex in a positive two-cycle target forces two distinct internal edges, and the generic edge bijection counts n*e_template+m. The exact three-vertex path attains simultaneous vertex/edge minima in this class. Decision and positive-uniform classes allow factor one; strict-factor attainment is not asserted. No unrestricted reduction optimum is claimed.',
        vertex_coordinate_optimal=True,edge_coordinate_optimal=True,template_optimality_proved=True,
        full_primitive_optimality=False,full_route_optimality=False,strict_division_helper_minimum_proved=False))
    edge_proofs=['NPFormal.FiniteEdgeCodes.sorted','NPFormal.FiniteEdgeCodes.sorted_unique',
        'NPFormal.FiniteEdgeCodes.other_sorted','NPFormal.FiniteEdgeCodes.two_edges',
        'NPFormal.TemplateEdgeCounts.symmetric','NPFormal.TemplateEdgeCounts.no_loops',
        'NPFormal.TemplateEdgeCounts.decode_encode','NPFormal.TemplateEdgeCounts.encode_decode',
        'NPFormal.TemplateEdgeCounts.witnesses','NPFormal.TemplateEdgeCounts.edge_count']
    components.append(dict(id='uniform-template-unordered-edge-counts',
        evidence='kernel_checked_component' if current and set(edge_proofs)<=audited else 'evidence_needs_refresh',
        lean_theorems=edge_proofs,lower_bounds={},upper_bounds={'vertices':'n*k','edges':'n*e_template+m'},
        applicable_contracts=['decision','exact','positive_uniform'],primitive_consumers=split_entries,
        scope='Every simple symmetric k-vertex template with k>=2 and the prescribed distinct in/out ports, over all source universes including zero and one. Target unordered edges are bijective with source-vertex/internal-template-edge pairs plus directed nonloop source arcs. Both edge-code inverses preserve the direction of opposite source arcs after sorting. This accounting does not require Hamiltonian reduction correctness and does not imply an optimum by itself.',
        semantic_verification=True,exact_parameters_verified=True,optimality_proved=False,
        full_primitive_optimality=False,full_route_optimality=False,strict_division_helper_minimum_proved=False))
    tsp_entries=[e['id'] for e in data['implementations'] if e['function']=='hamiltonian_to_tsp']
    cost_groups=[
        ('unsigned-width-and-cost-algebra',
         ['WeightedCosts.shift','WeightedCosts.lower_bound','WeightedCosts.tight','WeightedCosts.normalize',
          'WeightedCosts.below_minimum','WeightedCosts.affine_tight','BinaryWidths.positive',
          'BinaryWidths.fits','BinaryWidths.minimum','BinaryWidths.unique'],
         {},{},
         'Every finite list of natural costs. Subtracting a baseline requires every cost to be at least that baseline; budget equivalence also requires room for length*baseline. Below that minimum no tour is feasible. Positive unsigned widths include one bit for zero, fit the value, and are minimal. These are arithmetic interfaces, not runtime or unrestricted reduction bounds.'),
        ('hamiltonian-tsp-cost-semantics',
         ['HamiltonianCosts.reduction','HamiltonianCosts.count_eq','HamiltonianCosts.cost_formula',
          'HamiltonianCosts.accepts_equiv','HamiltonianCosts.zero_one_parameters',
          'HamiltonianCosts.metric_parameters','HamiltonianCosts.metric_triangle',
          'HamiltonianCosts.metric_positive','HamiltonianCosts.zero_one_nonmetric'],
         {},{'zero_one':['n','n*(n-1)/2',1,0,1],
             'positive_metric':['n','n*(n-1)/2',2,'n','max(1,bit_length(n))']},
         'Complete symmetric unsigned TSP with rooted reversal-canonical tours. Same-tour bijections hold in both alphabets, including zero witnesses below order three. Zero/one has budget zero and one-bit fields. Positive 1/2 has budget n and is metric; zero/one need not be metric even on a positive four-cycle. Full parameters and counts are proved, not the Python interpreter or graph solver implementation.'),
        ('hamiltonian-tsp-format-frontiers',
         ['HamiltonianCosts.unsigned_format_optimum','HamiltonianCosts.positive_format_optimum',
          'HamiltonianCosts.positive_cost_width','HamiltonianCosts.payload_comparison','HamiltonianCosts.payload_strict'],
         {'unsigned_payload':'n*(n-1)/2+1',
          'positive_alphabet_payload':'2*(n*(n-1)/2)+max(1,bit_length(n))'},
         {'unsigned_payload':'n*(n-1)/2+1',
          'positive_alphabet_payload':'2*(n*(n-1)/2)+max(1,bit_length(n))'},
         'Complete unsigned TSP format with an explicit injective retention map from every source vertex. Zero/one attains all N, pair-count, weight-width, budget-width and payload lower bounds. The separate positive-alphabet bound assumes a nominal cost at least two fits its weight width and budget is at least target order. It is not a minimum over all metric TSP encodings. Positive metricity is a distinct scenario, so H05 remains available beside the smaller ordinary H05Z.'),
        ('tight-tsp-support-count-transfer',
         ['WeightedTours.cost_lower','WeightedTours.cost_tight','WeightedTours.below_minimum',
          'WeightedTours.support_traversal','WeightedTours.tight_support','WeightedTours.tightReduction'],
         {},{},
         'Symmetric unsigned TSP with every offdiagonal cost at least base and budget exactly n*base. Its ordinary canonical tour set equals the Hamiltonian cycles of the offdiagonal base-cost support graph, with identity witness maps. A smaller budget is infeasible. Slack budgets do not admit this equivalence. This closes the semantic contract of the existing native support branch, not its mutable implementation or benchmark performance.')]
    for name,proofs,lower,upper,scope in cost_groups:
        required=['NPFormal.'+p for p in proofs]
        components.append(dict(id=name,
            evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
            lean_theorems=required,lower_bounds=lower,upper_bounds=upper,
            applicable_contracts=['decision','exact','positive_uniform'],primitive_consumers=tsp_entries,
            scope=scope,semantic_verification=True,
            format_optimality_proved=name=='hamiltonian-tsp-format-frontiers',
            full_primitive_optimality=False,full_route_optimality=False,
            strict_division_helper_minimum_proved=False))
    subset_entries=[e['id'] for e in data['implementations'] if e['function']=='subset_duality']
    subset_groups=[
        ('positive-signed-field-widths',
         ['SignedWidths.range_iff','SignedWidths.minimum','SignedWidths.unique','SignedWidths.magnitude_formula',
          'SignedWidths.field_fits','SignedWidths.field_minimum','SignedWidths.subtract_fits','SignedWidths.subtract_width'],
         {},{},
         'Arbitrary integers and finite integer lists, positive two-complement field widths, empty lists and the asymmetric negative boundary. Widths are minimal, and subtraction needs at most one extra bit beyond the larger operand field. Bounds alone do not make width zero a legal field. This is a reusable arithmetic interface, not a machine-runtime proof.'),
        ('simple-graph-complement-counts',
         ['FiniteRegions.card_complement','GraphComplements.offdiagonal','GraphComplements.diagonal',
          'GraphComplements.double_offdiagonal','GraphComplements.double_irreflexive',
          'GraphComplements.edge_partition','GraphComplements.edge_count','GraphComplements.edge_bound'],
         {},{'complement_edges':'n*(n-1)/2-m'},
         'Every symmetric finite adjacency table, counting unordered nonloop pairs. Complement clears its diagonal. Offdiagonal involution needs no irreflexivity premise; whole-adjacency involution requires the explicit no-loop premise. The generic list-cardinality partition counts occurrences and needs no uniqueness assumption. This is exact accounting, not an edge optimum by itself.'),
        ('graph-subset-duality-semantics',
         ['VertexSubsets.negate_negate','VertexSubsets.complement_card','VertexSubsets.independent_complement_clique',
          'VertexSubsets.clique_complement_independent','VertexSubsets.cover_negate_independent',
          'VertexSubsets.threshold_duality','SubsetDuality.convert_involution','SubsetDuality.semantics',
          'SubsetDuality.reduction','SubsetDuality.count_eq','SubsetBounds.output_edges','SubsetBounds.output_parameters'],
         {},{'vertices':'n','edges':'m or n*(n-1)/2-m','threshold':'k or n-k',
             'threshold_bits':'signed_width(k_target)','vertex_id_bits':'max(1,bit_length(n-1))','witness_bits':'n'},
         'All six directed clique/independent-set/vertex-cover maps and the three identities. Ordinary labelled Boolean subsets, every graph order and signed threshold, including negative and above-order values. Both ordinary witness inverse laws, finite counts and every destination parameter are proved. These adapters do not refine the mutable native search or arithmetic CNF/ILP backends.'),
        ('graph-subset-retained-format-coordinates',
         ['SubsetBounds.format_optimum','SubsetBounds.threshold_width_growth'],
         {'vertices':'n','threshold_bits':'signed_width(k_target)','vertex_id_bits':'max(1,bit_length(n-1))'},
         {'vertices':'n','threshold_bits':'signed_width(k_target)','vertex_id_bits':'max(1,bit_length(n-1))'},
         'Coordinate minima under an explicit injective retained-source-vertex map, the same transformed integer threshold, positive signed threshold fields and unsigned labels covering 0 through N-1. Exact duality attains these coordinates. This format statement covers decision and positive-uniform competitors satisfying its hypotheses; it makes no edge-coordinate or strict-factor attainment claim.'),
        ('graph-subset-fixed-codec-optimum',
         ['SubsetSignatures.independent_pair','SubsetSignatures.clique_pair','SubsetSignatures.probe_valid',
          'SubsetSignatures.signature_unique','SubsetSignatures.signature_edges',
          'SubsetSignatures.target_semantics','SubsetSignatures.fixed_codec_edges',
          'SubsetSignatures.candidateWitnesses','SubsetSignatures.candidate_factor_one',
          'SubsetSignatures.fixed_codec_optimum','witness_factor_one'],
         {'vertices':'n','edges':'m or n*(n-1)/2-m','threshold_bits':'signed_width(k_target)',
          'vertex_id_bits':'max(1,bit_length(n-1))','witness_bits':'n'},
         {'vertices':'n','edges':'m or n*(n-1)/2-m','threshold_bits':'signed_width(k_target)',
          'vertex_id_bits':'max(1,bit_length(n-1))','witness_bits':'n'},
         'Same n labelled vertices, no auxiliary witness coordinates, the prescribed Boolean converter and k-or-n-k bound map, one target adjacency table independent of k, and pointwise witness correctness for every signed k. Pair probes at a loose bound force every offdiagonal adjacency bit and hence the edge count. Positive signed/unsigned fields attain their minima. Candidate witness bijections force uniform factor one on positive instances; the positivity premise is essential. Decision equivalence or aggregate counts alone, threshold-dependent graphs, relabelled/alternate codecs and extra vertices are outside this class.')]
    for name,proofs,lower,upper,scope in subset_groups:
        required=['NPFormal.'+p for p in proofs]
        components.append(dict(id=name,
            evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
            lean_theorems=required,lower_bounds=lower,upper_bounds=upper,
            applicable_contracts=['exact'] if name=='graph-subset-fixed-codec-optimum' else ['decision','exact','positive_uniform'],
            primitive_consumers=subset_entries,scope=scope,semantic_verification=True,
            fixed_codec_optimality=name=='graph-subset-fixed-codec-optimum',
            retained_format_optimality=name=='graph-subset-retained-format-coordinates',
            strict_factor_excluded_on_positive_fixed_codec_instances=name=='graph-subset-fixed-codec-optimum',
            full_primitive_optimality=False,full_route_optimality=False,strict_division_helper_minimum_proved=False))
    ilp_entries=[e['id'] for e in data['implementations'] if e['function']=='subset_to_ilp']
    ilp_groups=[
        ('integer-dot-and-pair-rows',
         ['IntegerSums.total_congr','IntegerSums.total_add','IntegerSums.total_point','IntegerSums.dot_point',
          'IntegerSums.dot_constant','IntegerSums.dot_pair','IntegerSums.pair_support','IntegerSums.bit_count',
          'IntegerSums.independent_row','IntegerSums.cover_row','UnorderedConstraints.forall_edges'],
         {},{},
         'Actual signed integer dot products over arbitrary finite lists, one-hot and two-endpoint rows, constant cardinality rows and unordered symmetric graph constraints. Exactly-two nonzeros requires a duplicate-free index list, distinct endpoints and a nonzero coefficient. The statements evaluate emitted integer rows, not a source-defined validity predicate.'),
        ('empty-singleton-witness-resolution',
         ['FiniteResolution.empty','FiniteResolution.singleton','BinaryILP.true_unique','BinaryILP.false_empty'],
         {},{},
         'Arbitrary witness types with proved emptiness or an explicit unique witness on both sides. Both inverse laws are constructed without adding dummy Boolean choices. Binary ILP has ordinary zero-variable true/false instances. This does not discover emptiness or uniqueness of an arbitrary NP instance.'),
        ('binary-ilp-model-and-format-minima',
         ['SignedWidths.field_append','SignedWidths.field_replicate','SignedWidths.field_subset',
          'SignedWidths.field_ternary','BinaryILP.pack','BinaryILP.accepts_iff','BinaryILP.true_parameters',
          'BinaryILP.false_parameters','BinaryILP.true_format_minimum','BinaryILP.false_format_minimum',
          'ILPCosts.field_minimum','ILPCosts.pack_sublist'],
         {'true':[0,0,0,1,1,0],'false':[0,1,0,1,1,1]},
         {'true':[0,0,0,1,1,0],'false':[0,1,0,1,1,1]},
         'Dense Boolean ILP, positive two-complement coefficient/RHS fields and full Boolean-vector witnesses. Empty rows are real inequalities. The constant true format attains all coordinate minima; every unsatisfiable target needs a row and at least one RHS payload bit, attained by one empty row with RHS -1. Width minima otherwise fix the emitted integer data. Sublist deletion proves cost monotonicity only; a separate semantic argument must justify deletion.'),
        ('subset-ilp-ordinary-row-codecs',
         ['SubsetRows.edge_row_semantics','SubsetRows.cardinal_row_semantics','SubsetRows.source_characterization',
          'SubsetRows.raw_semantics','SubsetRows.regular_semantics','SubsetRows.omitted_cardinal',
          'SubsetRowBounds.conflict_count','SubsetRowBounds.row_count','SubsetRowBounds.row_nonzeros',
          'SubsetRowBounds.coefficient_bits','SubsetRowBounds.rhs_bits','SubsetRowBounds.payload_formula',
          'SubsetILP.rawWitnesses','SubsetILP.regularWitnesses','SubsetILP.reduction','SubsetILP.count_eq'],
         {},{'row_variables':'n','row_constraints':'q+A','row_nonzeros':'2*q+A*n'},
         'All signed thresholds in vertex cover, independent set and clique. Conflict pairs become actual signed two-endpoint inequalities; the cardinal row uses actual signed sums. The optional-row form omits cardinality only at proved vacuous bounds. The raw reference and compact map have ordinary ILP witness inverses and exact counts. Complete rows/NNZ/field-width/payload formulas are proved. General row-count optimality and alternative codecs/sparse formats are not inferred.'),
        ('subset-ilp-compact-boundaries',
         ['SubsetKernels.impossible_empty','SubsetKernels.extreme_word','SubsetKernels.canonical_source',
          'SubsetKernels.extreme_empty','SubsetILP.uniqueWitnesses','SubsetILPBounds.output_parameters',
          'SubsetILPBounds.row_dominance','SubsetILPBounds.compact_dominance'],
         {},{},
         'The unregistered compact identity-row base uses constant false instances at impossible bounds or invalid extreme witnesses, constant true instances for proved unique extreme witnesses, and ordinary rows with vacuous cardinality removed otherwise. Its complete vector and simultaneous coordinate dominance over the literal reference are proved. Registered V03/V03U maps consume this base through the separately proved polarity adapter; the final payload default can trade a larger RHS field for a smaller coefficient field. Constant regimes attain generic format minima. General row minima remain outside this component.')]
    for name,proofs,lower,upper,scope in ilp_groups:
        required=['NPFormal.'+p for p in proofs]
        components.append(dict(id=name,
            evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
            lean_theorems=required,lower_bounds=lower,upper_bounds=upper,
            applicable_contracts=['decision','exact','positive_uniform'],primitive_consumers=ilp_entries,
            scope=scope,semantic_verification=True,
            conditional_constant_format_minima=name=='binary-ilp-model-and-format-minima',
            coordinatewise_compaction_dominance=name=='subset-ilp-compact-boundaries',
            full_primitive_optimality=False,full_route_optimality=False,strict_division_helper_minimum_proved=False))
    polarity_groups=[
        ('boolean-ilp-polarity-bijections',
         ['BooleanSwitch.dot_affine','BooleanSwitch.row_semantics','BooleanSwitch.output_semantics',
          'BooleanSwitch.witnesses','BooleanSwitch.dimensions','BooleanSwitch.cost_dominance',
          'BooleanSwitch.zero_output','FiniteSelections.shrink_card','FiniteSelections.extend_card',
          'FiniteSelections.ofSize_value','FiniteSelections.independent_shrink','FiniteSelections.cover_extend'],
         {},{},
         'Every ordinary Boolean ILP and every Boolean mask, arbitrary signed coefficients/RHS, empty/repeated rows and free variables. Affine switching is an ordinary witness bijection with both inverses and preserves N/M/NNZ. Fields are repacked minimally. Prefix subsets and graph-monotone shrink/extend are constructive. This proves semantic transport, not that a best mask can be found in polynomial time.'),
        ('subset-polarity-exact-fields',
         ['FiniteRegions.any_positive','FiniteRegions.any_complement','SubsetFieldWidths.coefficient_positive',
          'SubsetFieldWidths.coefficient_bits','SubsetFieldWidths.rhs_bits','SubsetFieldWidths.closed_coefficient',
          'SubsetFieldWidths.closed_rhs','SubsetPolarity.rowMask_card','SubsetPolarityBounds.output_parameters'],
         {},{'N':'n or 0 in resolved cases','M':'q+A, or constant 0/1','NNZ':'2q+A*n, or zero',
             'fields':'closed formulas in T,q11,q00 and shifted signed bound','payload':'N*M*b_A+M*b_R'},
         'Actual integer rows for all three subset kinds, optional cardinality and arbitrary masks. General field formulas use selected cardinality and inside/outside conflict counts. The prefix references have complete piecewise vectors including constants, minimum positive fields and witness bits. Equal n,m,k and even equal counts do not determine the RHS width. These are exact accounting statements, not unrestricted matrix minima.'),
        ('subset-polarity-graph-optima',
         ['SubsetSwitch.width_character','SubsetSwitch.exists_one','SubsetSwitch.coefficient_two',
          'SubsetSwitch.prefix_rhs','SubsetSwitch.one_optimal','SubsetSwitch.no_one_optimal',
          'SubsetPolaritySelection.no_one_optimal'],
         {'N':'n','M':'q+1','NNZ':'2q+n','b_A':2,'b_R':'1 iff the characterized graph witness exists, else 2'},
         {'N':'n','M':'q+1','NNZ':'2q+n','b_A':2,'b_R':'1 iff the characterized graph witness exists, else 2'},
         'Fixed ordinary conflict/cardinality rows, at least one conflict edge and a retained cardinal row; competitors may complement any subset of variables and repack fields. With natural 0<=k<=n, one-bit RHS feasibility is equivalent to an exact-k independent set for cover rows, or an exact-k cover for noncover rows, in the conflict graph. Any one-bit mask attains all size coordinates. If no such graph witness exists, a balanced prefix attains the matching two-bit minimum. The prefix reference and the checked greedy improvement can miss an existing one-bit mask; neither a general polynomial optimal-mask finder nor other row/codec optima are asserted.'),
        ('cardinality-polarity-complete-frontier',
         ['CardinalityPolarity.negative_fields','CardinalityPolarity.balanced_fields',
          'CardinalityPolarity.two_candidate_cover','CardinalityPolarity.incomparable',
          'CardinalityPolarity.negative_minimal','CardinalityPolarity.balanced_minimal',
          'CardinalityPolarity.gap_one_minimum','CardinalityPolarity.payload_minimum',
          'SubsetPolaritySelection.empty_portfolio','SubsetPolaritySelection.empty_payload_minimal',
          'SubsetPolaritySelection.empty_unit_minimal','SubsetPolaritySelection.empty_gap_one'],
         {'b_A':1,'b_R':1},
         {'field_frontier':'(1,signed_width(-d)) and (2,1) for d>=2; only (1,1) for d=1',
          'minimum_dense_payload':'n+signed_width(-d)'},
         'No conflict rows and 0<k<n, retaining n Boolean variables and the one signed cardinal row. Here d=n-k for cover or k otherwise. Every mask is dominated by an all-negative or balanced candidate. Both candidates are Pareto minimal and incomparable when d>=2; at d=1 the all-negative candidate dominates every mask. All-negative has minimum dense payload in this class. These conclusions exclude dropping rows/variables, binary rank codecs, arbitrary matrices and sparse formats.'),
        ('subset-polarity-production-selector',
         ['SubsetPolarity.reduction','SubsetPolarity.count_eq','SubsetPolarityBounds.output_parameters',
          'SubsetPolaritySelection.loose_optimal','SubsetPolaritySelection.payload_dominance',
          'SubsetPolaritySelection.payload_below_raw','SubsetPolaritySelection.unit_capacity',
          'SubsetPolaritySelection.empty_incomparable'],
         {},{'unit_mode_coefficient_bits':2,'unit_mode_rhs_bits':2},
         'The prefix reference layer underlying six registered V03/V03U adapters for three source domains, arbitrary graph orders and signed thresholds. Both ordinary witness inverses, exact counts and full parameter vectors are proved. The default never increases dense payload over the compact identity or literal references. The unit-RHS mode has both fields at most two bits for every source. Vacuous-cardinality rows attain simultaneous field/cost minima in the fixed-row switching class. Cardinality-only unit mode remains for its smaller RHS field; default can have a larger RHS width. No separate strict-factor construction, solver performance improvement, machine-runtime refinement or full-grid optimum is inferred.')]
    for name,proofs,lower,upper,scope in polarity_groups:
        required=['NPFormal.'+p for p in proofs]
        components.append(dict(id=name,
            evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
            lean_theorems=required,lower_bounds=lower,upper_bounds=upper,
            applicable_contracts=['exact'],primitive_consumers=ilp_entries,scope=scope,semantic_verification=True,
            fixed_row_polarity_optimality=name=='subset-polarity-graph-optima',
            complete_cardinality_polarity_frontier=name=='cardinality-polarity-complete-frontier',
            payload_dominance_proved=name=='subset-polarity-production-selector',
            full_primitive_optimality=False,full_route_optimality=False,strict_division_helper_minimum_proved=False))
    followup_groups=[
        ('checked-polynomial-subset-mask-selector',
         ['SubsetGreedy.hint_length','SubsetGreedy.materialized_proposal',
          'CheckedPolarity.accepted_rhs','CheckedPolarity.accepted_optimal',
          'CheckedPolarity.never_worse_than_prefix','SubsetMaskBounds.parameters',
          'SubsetChecked.witnesses','SubsetChecked.reduction','SubsetChecked.count_eq',
          'SubsetChecked.dominance','SubsetChecked.payload_below_raw','SubsetChecked.unit_capacity',
          'SubsetChecked.output_parameters','SubsetChecked.accepted_optimal'],
         ilp_entries,['exact'],{},
         {'coefficient_bits_unit':2,'rhs_bits_unit':2,'cost':'no larger than the proved prefix reference'},
         'All six registered V03/V03U adapters now use two deterministic minimum-current-degree proposals with opposite label tie orders. The mask is accepted only at exact k and with no positive edge RHS, and only when the retained-cardinality prefix has a positive RHS. Arbitrary proposals have ordinary witness/count proofs and complete source-shape vectors; the resulting output dominates the prefix in every size coordinate. One-bit acceptance attains the fixed-row mask-class optimum. Constant, vacuous-cardinality and cardinality-only frontiers are retained. Greedy success on every graph, strict-factor minima, machine running time and solver speedups are not asserted.'),
        ('checked-independent-clique-partition-certificates',
         ['CliquePartitionCertificate.classes_check_iff','CliquePartitionCertificate.independent_check_iff',
          'CliquePartitionCertificate.check_iff','CliquePartitionCertificate.independent_upper',
          'CliquePartitionCertificate.independent_sizes','CliquePartitionCertificate.cover_sizes',
          'CliquePartitionCertificate.certified_one','CliquePartitionCertificate.certified_two_optimal',
          'CliquePartitionCertificate.candidate_facts','CliquePartitionCertificate.certified_optimal'],
         [],['exact'],{},
         {'certified_graph':'alpha=r when an r-element independent witness and r clique classes pass the checker'},
         'A supplied finite graph certificate has a checked Boolean frontend and an arbitrary-size independent-set upper bound. Matching independent witnesses give the full independent/cover cardinality spectra. Explicit shrink/complement masks attain simultaneous one/two-bit optima in the fixed conflict/cardinality-row class when a conflict is present. The Python optional certified_polarity_mask API checks labels, types, sizes and graph conditions. It is not an automatic registered branch, and no matching certificate is asserted for every graph.'),
        ('isolated-or-ilp-dense-format-coordinates',
         ['ILPCountBounds.decision_equivalent','BinaryILP.true_format_minimum',
          'ILPCountBounds.odd_factor_power','ILPCountBounds.mersenne_not_power',
          'ILPCountBounds.vector_lower','ILPCountBounds.strict_vector_lower',
          'ILPCountBounds.negative_count','ILPCountBounds.dense_optimal',
          'ILPCountBounds.strict_count','ILPCountBounds.strict_dense_optimal',
          'ILPCountBounds.exactWitnesses','ILPCountBounds.strictWitnesses',
          'SubsetOR.sourceWitnesses','SubsetOR.productionWitnesses','SubsetOR.production_count',
          'SubsetOR.production_eq_raw','SubsetOR.production_dense_optimal'],
         ['V03-independent-set'],['decision','exact','positive_uniform'],
         {'exact':[ 'k',1,1,1,'k+1'],'strict':['k+1',1,1,1,'k+2']},
         {'exact':['k',1,1,1,'k+1'],'strict':['k+1',1,1,1,'k+2']},
         'Isolated OR-k, k>=2, ordinary full Boolean-vector models and positive common two-complement fields. Competitors may use any finite signed integer matrix, every coefficient/RHS magnitude and any positive integer count multiplier. Count capacity and the odd nonpower-of-two factor prove N/M/field/dense-payload minima; a negative single row and one unused tag bit attain exact/strict coordinates with both ordinary witness inverses. Nonzero-count optimality is not proved. Decision elimination is separately valid for positive arity and has the constant-format minimum. The registered adapter bridge is edgeless independent set at threshold one; its ordinary count and actual payload output are proved. Other graph regimes, general CNF encodings and whole-grid optima are outside this result.')]
    for name,proofs,consumers,contracts,lower,upper,scope in followup_groups:
        required=['NPFormal.'+p for p in proofs]
        components.append(dict(id=name,evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
            lean_theorems=required,primitive_consumers=consumers,applicable_contracts=contracts,
            lower_bounds=lower,upper_bounds=upper,scope=scope,semantic_verification=True,
            full_primitive_optimality=False,full_route_optimality=False,strict_division_helper_minimum_proved=False))
    clausal_entries=[r['id'] for r in data['implementations'] if r['function']=='ilp_to_cnf' and r.get('options',{}).get('encoding','clausal')=='clausal']
    all_ilp_cnf=[r['id'] for r in data['implementations'] if r['function']=='ilp_to_cnf']
    weighted_groups=[
        ('signed-weighted-row-normalization',
         ['RowNormalization.row_le_semantics','RowNormalization.row_ge_semantics',
          'RowNormalization.normalized_bound_switch','RowNormalization.normalized_degree_switch',
          'RowNormalization.row_weight_switch','RowNormalization.le_value_switch','RowNormalization.ge_value_switch'],
         all_ilp_cnf,{}, {},
         'Every finite dense signed integer inequality on ordinary Boolean coordinates, including zero coefficients and empty domains. Both normalized sums, absolute weights and exact complementation invariants are proved. This component verifies algebra, not arithmetic-circuit implementation, running time, model-count normalization by itself or whole-primitive optimality.'),
        ('complete-single-clause-ilp-frontend',
         ['WeightedClause.complete_criterion','WeightedClause.support_forced',
          'WeightedClause.arbitrary_signed_necessary','WeightedClause.arbitrary_signed_occurrence_minimum',
          'RowClauseBridge.arbitrary_clause_necessary','RowClauseBridge.arbitrary_clause_occurrence_minimum',
          'RowClauseBridge.formulaWitnesses','RowClauseBridge.formula_parameters',
          'OrdinaryCNF.witnesses','OrdinaryCNF.enumeration_length',
          'ClausalFrontend.classification_complete','ClausalFrontend.support_check_iff',
          'ClausalFrontend.witnesses','ClausalFrontend.reduction','ClausalFrontend.count_eq',
          'ClausalFrontend.boundedWitnesses','ClausalFrontend.bounded_count',
          'ClausalFrontend.resolved_parameters','ClausalFrontend.regular_parameters','ClausalFrontend.bounded_parameters'],
         clausal_entries,{'single_clause_occurrences':'number of coefficients of magnitude at least positive normalized degree'},
         {'single_clause_occurrences':'same heavy support; attained by the emitted ordinary clause'},
         'Complete single-clause recognition and ordinary signed/repeated competing-clause occurrence minimum on the same declared coordinates. Raw and exact prefix-3-CNF ordinary witness/count/size maps cover every all-clausal/vacuous ILP and any individually impossible row, even beside arithmetic rows. Genuine mixed arithmetic inputs are explicitly unsupported by this Lean frontend. Unit-coordinate elimination, alternate codecs, multiple-clause minima, whole-formula optimum and the general arithmetic fallback are separate.'),
        ('additive-clausal-row-cost-dominance',
         ['WeightedRowCosts.direct_dominance','WeightedRowCosts.retained_support',
          'WeightedRowCosts.direct_width','WeightedRowCosts.aggregate_dominance'],
         clausal_entries,{}, {'direct_additive_cost':'no larger than the arithmetic row under h>=1, h<=q, W>=1'},
         'Abstract ordinary row cost vectors: direct prefix (S,1+3S,h+6S) versus joint-cell arithmetic (3qW+W-1,10qW+3(W-1)+Z,30qW+7(W-1)+2Z). Actual row support proves h<=nnz; shared overhead and private block decomposition are explicit premises of aggregate transport. Width at most three is separate; raw long-clause width can be larger. The actual full-constructor size comparison is in actual-clausal-frontend-reference-dominance. This abstract result does not prove propagation quality, machine time or unrestricted optimality.')]
    for name,proofs,consumers,lower,upper,scope in weighted_groups:
        required=['NPFormal.'+p for p in proofs]
        components.append(dict(id=name,evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
            lean_theorems=required,primitive_consumers=consumers,applicable_contracts=['exact'],
            lower_bounds=lower,upper_bounds=upper,scope=scope,semantic_verification=True,
            full_primitive_optimality=False,full_route_optimality=False,strict_division_helper_minimum_proved=False))
    circuit_groups=[
        ('functional-block-program-semantics',
         ['FunctionalBlocks.frame_semantics','FunctionalBlocks.ordinaryWitnesses',
          'FunctionalBlocks.count_eq','FunctionalBlocks.strict_count_eq',
          'FunctionalBlocks.taggedWitnesses','FunctionalBlocks.tagged_count',
          'FunctionalBlocks.Program.ordinaryWitnesses','FunctionalBlocks.Program.count_eq',
          'FunctionalBlocks.Program.concat_eval','FunctionalBlocks.Program.concat_rows',
          'FunctionalBlocks.Program.concat_framed','FunctionalBlocks.Program.concat_cost',
          'FunctionalBlocks.Program.ordinaryFramedWitnesses','FunctionalBlocks.Program.framed_count_eq',
          'FunctionalBlocks.Program.ordinaryAssertedWitnesses','FunctionalBlocks.Program.asserted_count_eq',
          'FunctionalBlocks.Program.source_preserved','FunctionalBlocks.Program.parameters',
          'FunctionalBlocks.Program.framed_parameters','FunctionalBlocks.Program.asserted_parameters',
          'FunctionalBlocks.Program.framed_width'],
         'Arbitrary total functional blocks, heterogeneous absolute-dimension programs, arbitrary initial CNF and final assertions. Concatenation, source-coordinate preservation, both ordinary witness inverses, exact counts, a single global factor-two tag and additive N/M/L/width accounting are proved, including empty programs and zero-size blocks. Independent fixtures compare actual half/full emitters and retained indices. Concrete word/comparator and complete mixed-row refinement are separate proved components; contextual optimality remains open.'),
        ('half-adder-three-contract-frontier',
         ['HalfAdderCell.semantics','HalfAdderCell.block','HalfAdderCell.parameters','HalfAdderCell.arithmetic',
          'HalfAdderBounds.strict_helper_lower','HalfAdderBounds.decision_size','HalfAdderBounds.strict_size',
          'HalfAdderBounds.decision_pareto','HalfAdderBounds.strict_pareto',
          'HalfAdderBounds.ordinaryWitnesses','HalfAdderBounds.strictWitnesses',
          'HalfAdderBounds.exact_count','HalfAdderBounds.strict_count',
          'HalfAdderBounds.construction_valid','HalfAdderBounds.strict_valid'],
         'Four distinct retained half-adder ports, width-at-most-three raw CNF and ordinary private helpers. Minimum-variable Pareto points (4,6,16) decision/exact and (5,6,16) strict positive multiplicity, attained at factor two. M/L minima apply at the minimum helper count; Larger-helper M/L and width-four tradeoffs, alternate codecs, aliased contexts and whole-word optima remain open. The minimum possible clause width over every helper count is closed in projected-cell-width-minimum. The native signed/aliased emitter has independent complete small-model comparisons. The strict point is a dominated reference, not an active primitive variant.'),
        ('counted-witness-cover-cost-checker',
         ['WitnessCover.bad_sound','WitnessCover.check_sound','WitnessCover.check_branch',
          'BoundedCatalogue.rawRows_complete','BoundedCatalogue.formula_representation',
          'BoundedCatalogue.exclusion','BoundedCatalogue.infeasible','BoundedCatalogue.size_lower'],
         'Complete finite witness-choice partitions and checked weighted-cover leaves; raw signed CNF catalogues include empty, repeated and tautological rows without increasing clause/occurrence costs. This verifies the checker and reflected exclusions, not an arbitrary catalogue supplied without its completeness proof, the Python interpreter or unrestricted reduction optimality.'),
        ('full-adder-three-contract-frontier',
         ['FullAdderCell.semantics','FullAdderCell.ordinaryWitnesses','FullAdderCell.parameters',
          'FullAdderCell.count_eq','FullAdderCell.strictWitnesses','FullAdderCell.strict_parameters',
          'FullAdderCell.strict_count_eq','FullAdderBounds.helper_lower','FullAdderBounds.strict_helper_lower',
          'FullAdderBounds.decision_size','FullAdderBounds.strict_size','FullAdderBounds.decision_pareto',
          'FullAdderBounds.strict_pareto','FullAdderBounds.ordinaryWitnesses','FullAdderBounds.strictWitnesses',
          'FullAdderBounds.exact_count','FullAdderBounds.strict_count','FullAdderBounds.construction_valid',
          'FullAdderBounds.strict_valid'],
         'Five distinct retained full-adder ports, width-at-most-three raw CNF and ordinary private helpers. Decision/exact minimum-variable Pareto point (6,10,30); strict positive multiplicity (7,10,30), attained at factor two. M/L minima are at the minimum helper count; larger-helper M/L tradeoffs, width four, alternate codecs, aliases and contextual/whole-word optima remain open. The runtime joint cell is the arithmetic default, with complete finite implementation comparisons; Complete mixed-row refinement is recorded in complete-mixed-ilp-ordinary-witnesses; whole-word optima remain open. The strict point is a dominated reference beside exact, not an active primitive variant.')]
    for name,proofs,scope in circuit_groups:
        required=['NPFormal.'+p for p in proofs]
        bounds=({'decision':[6,10,30],'exact':[6,10,30],'strict_uniform':[7,10,30]}
            if name=='full-adder-three-contract-frontier' else
            {'decision':[4,6,16],'exact':[4,6,16],'strict_uniform':[5,6,16]}
            if name=='half-adder-three-contract-frontier' else {})
        components.append(dict(id=name,evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
            lean_theorems=required,primitive_consumers=[],applicable_contracts=['decision','exact','positive_uniform'],
            lower_bounds=bounds,upper_bounds=bounds,scope=scope,semantic_verification=True,
            implementation_consumers=[('np.circuits.CircuitCNF.half_adder' if name=='half-adder-three-contract-frontier'
                else 'np.circuits.CircuitCNF.full_adder')] if bounds else [],
            full_primitive_optimality=False,full_route_optimality=False,
            strict_division_helper_minimum_proved=bool(bounds),strict_padding_dominated_by_exact=bool(bounds)))
    backend_groups=[
        ('guarded-functional-programs',
         ['BooleanCells.false_semantics','BooleanCells.and_semantics','BooleanCells.or_semantics',
          'BooleanCells.xor_semantics','BooleanCells.parameters','BooleanCells.width',
          'GuardedPrograms.normalized','GuardedPrograms.ordinaryWitnesses','GuardedPrograms.count_eq',
          'GuardedPrograms.strictWitnesses','GuardedPrograms.strict_count_eq','GuardedPrograms.parameters',
          'GuardedPrograms.prepend_valid','GuardedPrograms.prepend_parameters','GuardedPrograms.width'],
         [],{},
         'Raw assertion/gate order, arbitrary signed or aliased old coordinates, total-program prefixes and zero dimensions. Erasing assertions and lifting them to the final dimension preserves semantics; ordinary inverse maps, exact counts, one global factor-two tag and additive dimensions/costs/width are proved. General guarded-prefix concatenation and mixed-ILP wiring are proved in the full frontend components; optimality remains separate.'),
        ('joint-word-compiler-semantics',
         ['WordCircuits.compile_eval','WordCircuits.arithmetic','WordCircuits.modular',
          'WordCircuits.overflow','WordCircuits.no_overflow','WordCircuits.parameters',
          'WordCircuits.ordinaryWitnesses','WordCircuits.strictWitnesses','WordCircuits.strict_count_eq',
          'WordCircuits.compile_ids','WordCircuits.compile_carry','WordCircuits.withFalse_arithmetic',
          'WordCircuits.withFalse_parameters','WordCircuits.withFalse_count','WordCircuits.withFalse_bounded'],
         ['np.circuits.CircuitCNF.add_words'],
         {'shared_false':['n+1+3W','1+10W','1+30W'],'provided_carry':['n+3W','10W','30W']},
         'Actual LSB-first joint-cell word loop for every width, including zero, arbitrary signed/aliased preexisting inputs and retained unused source coordinates. Exact output IDs, modular sum, overflow, ordinary exact/strict inverse/count maps and closed parameters are proved. Native valid-input rows are unchanged. First/last-cell specialization and whole-word optimality remain open.'),
        ('unsigned-constant-comparator-semantics',
         ['ConstantComparison.compile_valid','ConstantComparison.compileLSB_valid',
          'ConstantComparison.digits_value','ConstantComparison.ordinaryWitnesses',
          'ConstantComparison.count_eq','ConstantComparison.strictWitnesses','ConstantComparison.strict_count_eq',
          'ConstantComparison.withFalse_valid','ConstantComparison.withFalse_parameters','ConstantComparison.bounded'],
         ['np.circuits.CircuitCNF.at_most_constant'],
         {'shared_false':['n+1+G','1+3G+Z','1+7G+2Z'],'provided_equal':['n+G','3G+Z','7G+2Z']},
         'Unsigned W-bit words and 0<=B<2^W; G=max(W-1,0), Z is the number of zero bound digits. The actual MSB-first guard-before-AND order and omitted final AND are preserved. Arbitrary signed/aliased old inputs, provided equal flags, exact/strict ordinary maps and parameters are proved. No comparator size minimum or runtime claim follows.'),
        ('modular-sum-comparator-and-cached-evaluation',
         ['ArithmeticCircuits.modular_valid','ArithmeticCircuits.integer_valid',
          'ArithmeticCircuits.ordinaryWitnesses','ArithmeticCircuits.strictWitnesses',
          'ArithmeticCircuits.count_eq','ArithmeticCircuits.strict_count_eq',
          'ArithmeticCircuits.parameters','ArithmeticCircuits.bounded',
          'MemoizedPrograms.eval_correct','MemoizedPrograms.valid_correct',
          'MemoizedPrograms.encode_correct','MemoizedPrograms.strict_encode_correct'],
         [],{'sum_le':['n+1+3W+G','1+10W+3G+Z','1+30W+7G+2Z']},
         'Ordinary exact/strict sum-then-compare maps, modular arithmetic and closed costs for every width. Integer comparison explicitly requires A+B<2^W. Cached Vector evaluation and encoded witnesses equal the extensional evaluator for every functional program, including empty/zero-helper blocks. Complete small-world, sampled large-word and cost-only wide-ID fixtures are distinct evidence scopes. The full mixed-ILP frontend is proved in its dedicated components; word/comparator optimality and machine performance remain open.')]
    for name,proofs,consumers,upper,scope in backend_groups:
        required=['NPFormal.'+p for p in proofs]
        components.append(dict(id=name,evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
            lean_theorems=required,primitive_consumers=[],implementation_consumers=consumers,
            applicable_contracts=['decision','exact','positive_uniform'],lower_bounds={},upper_bounds=upper,
            scope=scope,semantic_verification=True,full_primitive_optimality=False,full_route_optimality=False,
            strict_division_helper_minimum_proved=False))
    frontend_groups=[
        ('weighted-word-integer-accumulation',
         ['WeightedWords.mask_value','WeightedWords.modular','WeightedWords.no_overflow',
          'WeightedWords.chosen_width','WeightedWords.parameters','WeightedRows.integer_valid',
          'ArithmeticRow.mass_eq','ArithmeticRow.capacity','ArithmeticRow.integer_semantics'],
         {},
         'Every finite signed coefficient row, repeated actual word additions and the chosen binary capacity. Coefficient masking, integer normalization and the no-overflow premise are proved. Raw word and comparator constructors retain their established costs; endpoint/context specialization and optimality are open.'),
        ('complete-mixed-ilp-ordinary-witnesses',
         ['GuardedPrograms.concat_valid','GuardedPrograms.concat_parameters',
          'PrefixClauses.emit_valid','ClausePrograms.compile_valid','MixedBlocks.compile_valid',
          'HybridCompiler.compile_valid','HybridCompiler.ordinaryWitnesses',
          'ILPFrontend.pieces_semantics','ILPFrontend.witnesses','ILPFrontend.reduction',
          'ILPFrontend.count_eq','ILPFrontend.strictWitnesses','ILPFrontend.strict_count_eq'],
         {'exact_factor':1,'strict_reference_factor':2},
         'All ordinary finite signed binary ILPs, either clausal/default or arithmetic/reference policy, raw or prefix-three outputs. Mixed rows, shared false allocation, vacuous/impossible rows, empty matrices and unused coordinates have ordinary witness inverses and exact counts. A single free tag multiplies every valid source fiber by two and can be divided out. Exact dominates strict padding; that reference is not a new registered frontier variant. Finite implementation checks do not formally verify the Python interpreter.'),
        ('mixed-ilp-complete-parameter-vector',
         ['PrefixClauses.parameters','PrefixClauses.emit_width','MixedBlocks.parameters',
          'HybridCompiler.grouped_parameters','HybridCompiler.compile_width',
          'ILPFrontend.resolved_parameters','ILPFrontend.regular_parameters',
          'ILPFrontend.strict_parameters','ILPFrontend.width_eq'],
         {'N':'n+delta+3A+G+S','M':'delta+10A+3G+Z+C+3S',
          'L':'delta+30A+7G+2Z+H+6S','K':'maximum of actual clause widths and 3 for active arithmetic'},
         'Exact full-instance N/M/L and raw maximum width, with one false constant iff arithmetic remains and the separate zero-variable false shortcut. A=sum(q*W), G=sum(W-1), Z=sum(zero bound bits), C/H count direct clauses/literals, and S counts prefix helpers. Strict adds one coordinate only. ID widths are minimum positive binary widths. These are exact accounting results, not minima among all encoders.'),
        ('actual-clausal-frontend-reference-dominance',
         ['ILPSizeBounds.active_dominance','ILPSizeBounds.row_dominance',
          'ILPSizeBounds.summed_dominance','ILPSizeBounds.shared_dominance',
          'ILPSizeBounds.output_dominance','ILPSizeBounds.id_width_dominance'],
         {'reference_comparison':'default N/M/L/ID width <= arithmetic reference, for every input and either width mode'},
         'Actual complete constructors, including shared-constant allocation and global false/vacuous shortcuts. The default is coordinatewise no larger in N/M/L and ID width than this arithmetic reference. Raw long clauses can have larger maximum width; that tradeoff remains explicit. No unrestricted reduction optimum, machine-runtime bound or propagation/performance advantage is inferred.')]
    for name,proofs,upper,scope in frontend_groups:
        required=['NPFormal.'+p for p in proofs]
        components.append(dict(id=name,evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
            lean_theorems=required,primitive_consumers=all_ilp_cnf,
            applicable_contracts=['decision','exact','positive_uniform'],lower_bounds={},upper_bounds=upper,
            scope=scope,semantic_verification=True,
            relative_reference_dominance=name=='actual-clausal-frontend-reference-dominance',
            full_primitive_optimality=False,full_route_optimality=False,strict_division_helper_minimum_proved=False))
    seeded_proofs=['WeightedRows.compareWord_valid','WeightedRows.compareWord_parameters',
        'WeightedRows.compareWord_bounded','SeededWords.modular','SeededWords.reference_value',
        'SeededWords.no_overflow','SeededWords.parameters','SeededWords.reference_savings',
        'SeededRows.modular_valid','SeededRows.integer_valid','SeededRows.parameters',
        'SeededRows.width_three','SeededRows.reference_savings','SeededRows.ordinaryWitnesses',
        'SeededRows.encode_eval','SeededRows.count_eq','SeededRows.strictWitnesses',
        'SeededRows.strict_count_eq','SeededRows.integerWitnesses','SeededRows.integer_count_eq']
    required=['NPFormal.'+p for p in seeded_proofs]
    components.append(dict(id='seeded-weighted-word-reference-savings',
        evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
        lean_theorems=required,primitive_consumers=[],
        implementation_consumers=['np.encodings.weighted_words.emit'],
        applicable_contracts=['decision','exact','positive_uniform'],lower_bounds={},
        upper_bounds={'row_N':'n+1+3W*max(q-1,0)+G','row_M':'1+10W*max(q-1,0)+3G+Z',
            'row_L':'1+30W*max(q-1,0)+7G+2Z',
            'nonempty_reference_savings':['3W','10W','30W']},
        scope='First-term seeding with the retained raw full-adder and comparator. Modular arithmetic is unconditional; integer arithmetic requires sufficient capacity. Exact and factor-two ordinary witness/count maps include zero fibers. These are construction costs and strict savings over the old reference, not optimality lower bounds. The current full ILP compiler still uses the old accumulator; promotion requires its unary low-width and full-instance accounting adapters.',
        semantic_verification=True,relative_reference_dominance=True,
        full_primitive_optimality=False,full_route_optimality=False,
        strict_division_helper_minimum_proved=False))
    width_groups=[
        ('ordinary-boundary-fiber-transport',
         ['CountedFibers.enumeration_length','CountedFibers.count_of_equiv','CountedFibers.counted_unique',
          'CountedFibers.paddedWitnesses','CountedFibers.padded_count','CountedFibers.padded_counted',
          'CountedFibers.reindexedWitnesses','CountedFibers.reindexed_count','CountedFibers.reindexed_counted'],
         'Actual ordinary boundary fibers over every complete finite Boolean target domain. Unique canonical completions give exact counts; a free last bit multiplies every fiber by two, including zero fibers; coordinate bijections preserve every fiber. Both actual inverse maps are supplied. These are semantic/count transport laws, not optimization or runtime claims.'),
        ('projected-cell-width-minimum',
         ['MajorityClosure.formula_closed','MajorityClosure.projected_closed',
          'MajorityClosure.counted_width_lower','MajorityClosure.coded_width_lower',
          'MajorityClosure.zero_factor_counterexample',
          'CellWidths.not_closed','CellWidths.exact','CellWidths.strict','CellWidths.rawWitnesses',
          'CellWidths.ordinaryWitnesses','CellWidths.strictWitnesses',
          'CellWidths.minimum_width','CellWidths.counted_minimum_width','CellWidths.width','CellWidths.strict_width',
          'CellWidthCodecs.prefix_code','CellWidthCodecs.half_wanted','CellWidthCodecs.full_wanted',
          'CellWidthCodecs.half_lower','CellWidthCodecs.full_lower','CellWidthCodecs.half_exact',
          'CellWidthCodecs.full_exact','CellWidthCodecs.half_strict','CellWidthCodecs.full_strict',
          'CellWidthCodecs.half_minimum','CellWidthCodecs.full_minimum',
          'CellWidthCodecs.half_construction_width','CellWidthCodecs.full_construction_width',
          'CellWidthCodecs.half_strict_width','CellWidthCodecs.full_strict_width'],
         'Retained half/full-adder and AND/OR/XOR boundary relations with coordinate-projection decoders. Every decision representation requires maximum clause width at least three, with arbitrary target coordinate type and no helper-count bound. Every positive exact/uniform fiber contract implies the decision contract; q=0 is explicitly excluded. Actual native and adder-catalogue exact/factor-two constructions attain width three. Complete-world prefix/wanted codecs connect the existing adder catalogue contracts for every helper count and positive lower count, with any optional upper bound. This does not prove larger-helper M/L optima, width-four tradeoffs, contextual alias/constant optima, nonlocal codec optima or whole-primitive/route optimality.')]
    for name,proofs,scope in width_groups:
        required=['NPFormal.'+p for p in proofs]
        minimum=name=='projected-cell-width-minimum'
        components.append(dict(id=name,evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
            lean_theorems=required,primitive_consumers=[],
            implementation_consumers=['np.circuits.CircuitCNF.'+method for method in
                ('half_adder','full_adder','and_gate','or_gate','xor_gate')] if minimum else [],
            applicable_contracts=['decision','exact','positive_uniform'],
            lower_bounds={'maximum_clause_width':3} if minimum else {},
            upper_bounds={'maximum_clause_width':3} if minimum else {},
            attained_factors=[1,2] if minimum else [],
            unrestricted_helper_count_width_minimum=minimum,
            scope=scope,semantic_verification=True,full_primitive_optimality=False,full_route_optimality=False,
            strict_division_helper_minimum_proved=False))
    parity_groups=[
        ('ordinary-cnf-helper-slicing',
         ['CNFSlices.restrict_truth','CNFSlices.slice_truth','CNFSlices.width',
          'FiniteCNFSlices.split_truth','FiniteCNFSlices.flatten_truth',
          'FiniteCNFSlices.ordinaryWitnesses','FiniteCNFSlices.ordinary_count',
          'FiniteCNFSlices.fiberWitnesses','FiniteCNFSlices.fiber_count'],
         ['np.encodings.cnf_slices.restrict_prefix'],{}, {},
         'Arbitrary raw ordinary finite CNFs, fixed complete private assignments, coordinate splitting/flattening and both whole-model/per-boundary inverse and count laws. Full restriction preserves truth unconditionally; omitting boundary-only rows requires the explicit redundancy premise. Repetitions, empty rows and free coordinates are retained. No optimum is claimed.'),
        ('isolated-model-clause-bound',
         ['IsolatedModels.critical_coordinate','IsolatedModels.clause_lower'],
         [],{'clauses':'at least the number of coordinates of an isolated model'}, {},
         'Any raw finite CNF with an isolated satisfying assignment has at least as many clauses as coordinates. Every one-coordinate flip must be rejected. No width, normalization or helper bound is assumed. The isolated-model premise is essential; this is not a general CNF size minimum.'),
        ('retained-parity-minimum-variable-frontier',
         ['ParityCensus.capacity','ParityCensus.fixed_capacity',
          'ParityRelations.binary_cnf_capacity','ParityBounds.decision_width_lower',
          'ParityBounds.multiplier_capacity','ParityBounds.decision_pareto',
          'ParityBounds.exact_pareto','ParityBounds.strict_pareto',
          'ParityBounds.minimum_decision_counted','ParityBounds.exact_optimal_at_minimum',
          'ParityBounds.strict_optimal_at_minimum','ParitySumCell.ordinaryWitnesses',
          'ParitySumCell.strictWitnesses','ParitySumCell.no_uniform_factor',
          'SumBit.value','SumBit.parameters','SumBit.ordinaryWitnesses','SumBit.strictWitnesses',
          'ParityNative.rows_equal'],
         ['np.circuits.CircuitCNF.sum_bit','np.encodings.sum_bit.emit'],
         {'decision_at_minimum_N':[5,8,24],'exact_at_minimum_N':[5,8,24],
          'strict_uniform_at_minimum_N':[6,8,24],'maximum_clause_width':3,
          'uniform_capacity':'2*q <= 2^h'},
         {'decision_at_minimum_N':[5,8,24],'exact_at_minimum_N':[5,8,24],
          'strict_uniform_at_minimum_N':[6,8,24],'maximum_clause_width':3},
         'Four distinct retained ports with even parity and projection decoder, arbitrary raw ordinary width-at-most-three clauses. Decision/exact need at least one private helper; at that minimum N=5, M>=8 and L>=24, and every decision representation is automatically exact. Strict positive-uniform q>=2 needs two helpers; at N=6 it forces q=2 and M>=8,L>=24. Actual two-XOR sum-only and factor-two padded constructions attain these bounds, with both ordinary inverse/count maps and exact native row correspondence. Width at least three and 2*q<=2^h hold for arbitrary helper counts. Larger-helper M/L tradeoffs, width-four representations, alternate decoders, contextual aliases and whole-word/primitive/route optima remain open.')]
    for name,proofs,consumers,lower,upper,scope in parity_groups:
        required=['NPFormal.'+p for p in proofs]
        minimum=name=='retained-parity-minimum-variable-frontier'
        components.append(dict(id=name,evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
            lean_theorems=required,primitive_consumers=[],implementation_consumers=consumers,
            applicable_contracts=['decision','exact','positive_uniform'],lower_bounds=lower,upper_bounds=upper,
            attained_factors=[1,2] if minimum else [],semantic_verification=True,
            minimum_variable_pareto_proved=minimum,unrestricted_helper_count_width_minimum=minimum,
            scope=scope,full_primitive_optimality=False,full_route_optimality=False,
            strict_division_helper_minimum_proved=minimum))
    word_groups=[
        ('modular-word-endpoint-semantics',
         ['ModularWords.compile_eval','ModularWords.modular','ModularWords.integer',
          'ModularWords.parameters','ModularWords.positive_parameters','ModularWords.reference_savings',
          'ModularWords.bounded','ModularWords.ordinaryWitnesses','ModularWords.strictWitnesses',
          'ModularWords.count_eq','ModularWords.strict_count_eq','ModularWords.output_parameters',
          'ModularWords.framedWitnesses','ModularWords.strictFramedWitnesses',
          'ModularWords.framed_count_eq','ModularWords.strict_framed_count_eq','ModularWords.framed_parameters'],
         ['np.circuits.CircuitCNF.add_words_modular','np.encodings.modular_words.emit'],
         {'H':'W=0:0; W=1:1; W>=2:3W-2','M':'W=0:0; W=1:4; W>=2:10W-6',
          'L':'W=0:0; W=1:12; W>=2:30W-20'},
         'Actual signed/aliased low-word addition, including zero source/word dimensions and no required false coordinate. First half, middle full, final sum-only cells have modular semantics, integer semantics with capacity, raw and framed ordinary exact/tagged inverse/count/vector proofs. With a matching false initial carry, the retained full-cell loop has two more coordinates, six more clauses and twenty more occurrences for W>=2. Singleton costs are separately proved. This is a constructor comparison, not whole-word or contextual optimality. The old overflow-returning interface is unchanged.'),
        ('parameterized-weighted-accumulator-and-row',
         ['WordBackends.value','WordBackends.modular_le_full','WordBackends.modular_gap',
          'WeightedAccumulator.modular','WeightedAccumulator.no_overflow',
          'WeightedAccumulator.parameters','WeightedAccumulator.full_compile','WeightedAccumulator.modular_le_full',
          'AccumulatorRows.modular_valid','AccumulatorRows.integer_valid','AccumulatorRows.parameters',
          'AccumulatorRows.withFalse_parameters','AccumulatorRows.ordinaryWitnesses',
          'AccumulatorRows.strictWitnesses','AccumulatorRows.count_eq','AccumulatorRows.strict_count_eq',
          'AccumulatorRows.integerWitnesses','AccumulatorRows.integer_count_eq',
          'AccumulatorRows.full_compile','AccumulatorRows.modular_le_full','AccumulatorRows.modular_width_three',
          'GuardedPrograms.sourceConstraints_valid'],
         ['np.encodings.weighted_words.emit'],
         {'N':'n+1+H(W)*A+G+tag','M':'1+M(W)*A+3G+Z','L':'1+L(W)*A+7G+2Z'},
         'A=max(q-1,0), G=max(W-1,0), Z=W-popcount(B). A backend interface proves seeded accumulation, comparison, counts and costs once for every admitted total word adder. Its full backend equals the previous seeded constructor literally; the modular backend is coordinatewise no larger. Exact and one-global-tag ordinary maps include zero fibers. Arbitrary provided widths have modular row meaning; integer meaning requires mass<2^W. Maximum width three is proved when W*A+G>0. The registered default ILP frontend now uses the modular seeded backend. Generic mixed/hybrid and full-ILP adapters prove semantics, count maps, grouped costs and reference dominance. Further contextual simplification and unrestricted optima remain open.')]
    for name,proofs,consumers,upper,scope in word_groups:
        required=['NPFormal.'+p for p in proofs]
        components.append(dict(id=name,evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
            lean_theorems=required,primitive_consumers=[],implementation_consumers=consumers,
            applicable_contracts=['decision','exact','positive_uniform'],lower_bounds={},upper_bounds=upper,
            scope=scope,semantic_verification=True,relative_reference_dominance=True,
            full_primitive_optimality=False,full_route_optimality=False,strict_division_helper_minimum_proved=False))
    promotions={
        'weighted-word-integer-accumulation':['WeightedAccumulator.modular','WeightedAccumulator.no_overflow','ArithmeticDomain.pieces_supported'],
        'complete-mixed-ilp-ordinary-witnesses':['ILPBackend.witnesses','ILPBackend.count_eq','ModularILP.witnesses','ModularILP.count_eq','ModularILP.strictWitnesses','ModularILP.strict_count_eq'],
        'mixed-ilp-complete-parameter-vector':['ModularILP.regular_parameters','ModularILP.resolved_parameters','ModularILP.width_eq','ModularILP.strict_parameters','ModularILPCosts.balances','ModularILPCosts.addition_capacity','ModularILPCosts.grouped_parameters'],
        'actual-clausal-frontend-reference-dominance':['ModularILP.reference_dominance','ModularILP.arithmetic_dominance','ModularILP.id_width_dominance','ModularILP.reference_width']}
    ilp_consumers=[e['id'] for e in data['implementations'] if e['function']=='ilp_to_cnf']
    for component in components:
        extra=promotions.get(component['id'])
        if extra:
            component['lean_theorems'] += ['NPFormal.'+name for name in extra]
            component['evidence']='kernel_checked_component' if current and set(component['lean_theorems'])<=audited else 'evidence_needs_refresh'
            component['scope'] += ' The actual default now uses the seeded modular backend, with shared full-frontend proofs in ModularILP.'
        if component['id']=='mixed-ilp-complete-parameter-vector':
            component['upper_bounds'].update(N='n+delta+3A-2T+G+S',M='delta+10A-6T+3G+Z+C+3S',L='delta+30A-20T+7G+2Z+H+6S')
            component['scope']='Default A=sum(W*(q-1)), T=sum(q-1), A>=2T; G=sum(W-1), Z=sum(zero bound bits), C/H count direct clauses/literals, S counts prefix helpers. Exact grouped N/M/L, raw maximum width, source ID width and global false/free shortcuts are proved. The old unseeded reference uses A=sum(W*q),T=0. No unrestricted minimum follows.'
        if component['id']=='parameterized-weighted-accumulator-and-row':
            component['primitive_consumers']=ilp_consumers
    extra_groups=[
        ('complete-modular-ilp-backend',
         ['RowBackends.modular_le_reference','MixedBackend.compile_price_le','HybridBackend.compile_price_le','ILPBackend.price_le','ModularILP.count_eq','ModularILP.strict_count_eq','ModularILP.reference_dominance','ModularILP.width_eq','ModularILPCosts.grouped_parameters'],
         ilp_consumers,{},
         {'N':'n+delta+3A-2T+G+S','M':'delta+10A-6T+3G+Z+C+3S','L':'delta+30A-20T+7G+2Z+H+6S'},
         'Parameterized complete mixed signed-ILP compilers, constant-free clausal branch, modular seeded default and unchanged unseeded reference. Generic row-price dominance lifts to actual N/M/L; maximum width and binary IDs have separate proved adapters. Ordinary exact/tagged maps include both inverses and zero fibers. Constructor improvement only; no whole-transform optimality or machine-runtime claim.'),
        ('two-bit-modular-addition-variable-minimum',
         ['ProjectedCatalogue.bad_checked','ProjectedCatalogue.decision_valid','ProjectedCatalogue.free_projected','TwoBitAddition.no_one_helper','TwoBitAddition.integer_meaning','TwoBitAddition.decision_helper_lower','TwoBitAddition.counted_helper_lower','TwoBitAddition.construction_valid','TwoBitAddition.construction_minimum_helpers','TwoBitAddition.strict_valid','TwoBitAddition.ordinaryWitnesses','TwoBitAddition.strictWitnesses'],
         [],{'private_variables_decision':2,'private_variables_exact':2,'private_variables_positive_uniform_lower':2},
         {'exact':[8,14,40],'strict_reference':[9,14,40]},
         'Six distinct retained ports for S=(A+B) mod4, raw clauses of length<=3, arbitrary private variables and projection decoder. At least two private variables are required even for decision correctness, with no clause-count budget; the actual endpoint constructor attains the bound exactly. Clause/literal minima, strict-factor variable minimum, other decoders and larger words remain open. The padded factor-two point is dominated; novelty is unestablished.')]
    for name,proofs,consumers,lower,upper,scope in extra_groups:
        required=['NPFormal.'+name for name in proofs]
        components.append(dict(id=name,evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
            lean_theorems=required,primitive_consumers=consumers,applicable_contracts=['decision','exact','positive_uniform'],
            lower_bounds=lower,upper_bounds=upper,scope=scope,semantic_verification=True,
            relative_reference_dominance=not bool(lower),full_primitive_optimality=False,
            full_route_optimality=False,strict_division_helper_minimum_proved=False))
    numeric_entries=[e['id'] for e in data['implementations'] if e['function'] in ('numeric_to_ilp','sum_to_knapsack')]
    numeric_ilp_entries=[e['id'] for e in data['implementations'] if e['function']=='numeric_to_ilp']
    numeric_groups=[
        ('numeric-linear-pair-ordinary-witnesses',
         ['LinearPairs.semantics','LinearPairs.witnesses','LinearPairs.count_eq','NumericILP.sumReduction',
          'NumericILP.knapsackReduction','NumericILP.sum_count','NumericILP.knapsack_count',
          'NumericILP.sumToKnapsackReduction','NumericILP.sumToKnapsack_count'],numeric_entries,{},
         {'variables':'n','ilp_rows':2},
         'Actual indexed nonnegative subset sum and knapsack to signed Boolean ILP, and subset sum to knapsack. Arbitrary-size ordinary witness bijections and exact finite counts include zero items, empty instances and padded declared widths. Decision correctness follows. No general optimum follows.'),
        ('numeric-linear-pair-complete-fields',
         ['LinearPairs.parameters','LinearPairs.nonzeros','LinearPairs.payload','NumericILP.sum_parameters',
          'NumericILP.knapsack_parameters','NumericILP.sumToKnapsack_parameters','NumericILP.sum_width_bounds',
          'NumericILP.knapsack_width_bounds','NumericILP.sum_payload_bound','NumericILP.knapsack_payload_bound'],
         numeric_ilp_entries,{},
         {'variables':'n','rows':2,'coefficient_bits':'<=max(source coefficient widths)+1',
          'rhs_bits':'<=max(source bound widths)+1','dense_payload':'2*n*bA+2*bR'},
         'Exact actual coefficient/RHS folds, nonzero count and dense payload, with universal polynomial bit bounds from declared unsigned source widths. Source padding is retained by the sum-to-knapsack map; signed ILP fields are recomputed minimally for the actual matrix. Other encodings and runtime remain separate.'),
        ('all-helper-projected-ilp-row-minimum',
         ['ProjectedILP.dot_minimum','ProjectedILP.xor_not_one_row','ProjectedILP.matrix_projection',
          'ProjectedILP.signed_matrix_rows_minimum','ProjectedILP.positive_uniform_rows_minimum',
          'ProjectedILP.strict_private_minimum','ProjectedILP.two_item_attainment','ProjectedILP.xorBoolWitnesses',
          'ProjectedILP.xor_model_count','ProjectedILP.xor_fibers'],[],
         {'rows_decision':2,'rows_exact':2,'rows_positive_uniform':2,'strict_private_variables':1},
         {'exact_variables':2,'exact_rows':2,'strict_reference_variables':3,'strict_reference_rows':2},
         'Two distinct retained Boolean ports with XOR relation, arbitrary signed integer matrix and unrestricted private Boolean coordinates. A common row-minimizing private assignment excludes one row for every helper count. Exact and positive-uniform fibers inherit the row bound; strict fibers require at least one private bit. Actual two-row exact and tagged constructions attain these coordinates with ordinary inverse/count maps and factor 2^h. The padded strict point is dominated by exact. Nonprojective codecs can use a zero-row one-bit target; general numeric-instance row minima, fields/nonzeros/payload optima and whole transforms remain open.')]
    numeric_groups += [
        ('projected-ilp-complete-field-pareto',
         ['ProjectedILPFields.xor_signs','ProjectedILPFields.decision_frontier_lower',
          'ProjectedILPFields.strict_frontier_lower','ProjectedILPFrontier.decision_complete',
          'ProjectedILPFrontier.counted_complete','ProjectedILPFrontier.strict_complete',
          'ProjectedILPFrontier.direct_decision_pareto','ProjectedILPFrontier.narrow_decision_pareto',
          'ProjectedILPFrontier.direct_strict_pareto','ProjectedILPFrontier.narrow_strict_pareto',
          'ProjectedILPNarrow.witnesses','ProjectedILPNarrow.per_fiber_count'],[],
         {'source_nonzeros':4,'coefficient_bits':2,'rows':2,'unit_rhs_private_variables':1,
          'unit_rhs_nonzeros':5,'strict_private_variables':1,'strict_unit_rhs_private_variables':2},
         {'decision_exact_pareto':[[2,2,4,2,2,12],[3,2,5,2,1,14]],
          'strict_pareto':[[3,2,4,2,2,16],[4,2,5,2,1,18]]},
         'Complete attained Pareto classification in (N,rows,NNZ,bA,bR,dense payload), two distinct retained XOR ports, arbitrary private Boolean coordinates, arbitrary integer rows and positive declared signed fields, coordinate projection decoder. No finite helper/row/coefficient search bound appears. Positive uniform fibers allowing q=1 share the decision/exact frontier; strict division may choose any known q>1 and both points attain q=2. This is not the frontier for a separately prescribed q>2, sparse formats, alternate codecs or whole reductions. Exact dominates the free-tag strict reference if the counting contract is allowed to change.'),
        ('signed-equality-unit-rhs-ordinary-fields',
         ['UnitRHSEqualityCore.characterization','UnitRHSEqualityCore.helper_width',
          'UnitRHSEquality.semantics','UnitRHSEquality.witnesses','UnitRHSEquality.count_eq',
          'UnitRHSEquality.nonzeros','UnitRHSEquality.coefficient_bits','UnitRHSEquality.payload',
          'UnitRHSEquality.sumReduction','UnitRHSEquality.sum_count','UnitRHSEquality.sum_payload_bound',
          'UnitRHSStrict.witnesses','UnitRHSStrict.count_factor','UnitRHSStrict.count_division',
          'UnitRHSStrict.parameters','UnitRHSStrict.payload','UnitRHSStrict.sumWitnesses','UnitRHSStrict.sum_count'],[],{},
         {'N':'exact:n+1; strict:n+2','rows':2,'rhs_bits':1,
          'NNZ':'2*nnz(a)+[T!=0]+[T!=1]','bA':'max(field(a,-a),signed_width(-T))',
          'dense_payload':'2*N*bA+2'},
         'Arbitrary signed linear equality S=T uses S-T*t<=0 and -S+(T-1)*t<=-1, with unique t=true. Actual declared indexed subset-sum adapters inherit ordinary inverses/counts and polynomial bit bounds. A single free bit gives an ordinary source-model/tag bijection and exact factor-two division; it is dominated by exact and retained as a test reference. Empty/zero/signed/wide instances are included. Correctness and constructor fields are proved; no general equality transformation optimum or runtime result follows.'),
        ('generic-ilp-free-bit-count-transport',
         ['ILPFreeBit.semantics','ILPFreeBit.witnesses','ILPFreeBit.encode_value',
          'ILPFreeBit.count_factor','ILPFreeBit.count_division','ILPFreeBit.row_nonzeros',
          'ILPFreeBit.parameters','ILPFreeBit.payload'],[],{},
         {'N':'n+1','rows':'m','NNZ':'unchanged','bA':'unchanged','bR':'unchanged',
          'dense_payload':'source_payload+m*bA'},
         'Any valid signed Boolean ILP, including zero rows/variables, false systems and padded declared fields. Appending a zero column leaves every original predicate independent of the tag and supplies both ordinary source-model/tag inverse laws, exact count doubling and division. This is a reusable dominated strict reference, not an exact raw-source bijection, strict-factor minimum or new frontier primitive.')]
    for name,proofs,consumers,lower,upper,scope in numeric_groups:
        required=['NPFormal.'+name for name in proofs]
        components.append(dict(id=name,evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
            lean_theorems=required,primitive_consumers=consumers,applicable_contracts=['decision','exact','positive_uniform'],
            lower_bounds=lower,upper_bounds=upper,scope=scope,semantic_verification=True,
            exact_parameters_verified=True,relative_reference_dominance=False,
            full_primitive_optimality=False,full_route_optimality=False,
            strict_division_helper_minimum_proved=bool(lower),novelty='unestablished; standard affine threshold argument'))
        if name=='generic-ilp-free-bit-count-transport':
            components[-1]['applicable_contracts']=['positive_uniform']
        if name in ('signed-equality-unit-rhs-ordinary-fields','generic-ilp-free-bit-count-transport',
                    'projected-ilp-complete-field-pareto'):
            components[-1]['implementation_consumers']=['np.encodings.linear_equality']
    normalization_groups=[
        ('partition-normalization-and-ordinary-sum-map',
         ['PartitionCore.complement_weight','PartitionCore.raw_complement','PartitionCore.phaseWitnesses',
          'PartitionCore.raw_count','PartitionCore.empty_counts','PartitionCore.tailWitnesses',
          'PartitionSum.reduction','PartitionSum.count_eq','PartitionSum.parameters','PartitionSum.payload_bound',
          'PartitionSum.raw_count_recovery'],{},
         'Positive indexed partition uses first bit false when nonempty and one empty witness. The retained reference drops the fixed first bit, resolves odd totals, and has ordinary inverse/count and exact parameter/polynomial payload proofs. Complement phase gives raw_count=2*normalized_count for nonempty and factor one when empty. Recovering raw source count in this direction multiplies target count; it is not target-to-source division. No general transform optimum follows.'),
        ('unsigned-sum-fields-and-false-format-minimum',
         ['UnsignedFields.fits','UnsignedFields.minimum','UnsignedFields.field_eq_width_maximum',
          'SumNormalize.witnesses','SumNormalize.count_eq','SumNormalize.fields_minimum',
          'SumNormalize.field_dominance','SumNormalize.payload_dominance','SumNormalize.empty_payload_optimum',
          'SumResolve.value_bound','SumResolve.witnesses','SumResolve.count_eq','SumResolve.dominance',
          'SumResolve.resolved_optimum','SumResolve.packed_fields','SumResolve.idempotent'],
         {'resolved_false_format':[0,1,1,1]},
         'For any declared nonnegative indexed Subset Sum instance, compact actual unsigned fields and resolve target>total to the zero-item target-one false instance. Ordinary inverses, exact counts, idempotence and coordinatewise dominance are proved. Zero-weight free choices are retained. Fields are minimum for emitted values; resolved false has minimum (N,bA,bT,payload)=(0,1,1,1) among valid instances in this format. This is not unrestricted feasible-instance or reduction optimality.'),
        ('packed-partition-reference-dominance',
         ['PartitionPacked.reduction','PartitionPacked.count_eq','PartitionPacked.reference_dominance',
          'PartitionPacked.payload_bound','PartitionPacked.variables_bound','PartitionPacked.raw_count_recovery',
          'PartitionPacked.parameters','PartitionPacked.fields_minimum','PartitionPacked.normalization_fixed'],{},
         'Actual registered partition_to_sum now composes the direct tail map with shared certified false resolution and field packing. Both ordinary inverses, exact normalized counts, raw orientation recovery, complete output vectors and polynomial payload bounds are checked. Every (N,bA,bT,payload) coordinate is no larger than the old constructor; examples strictly improve payload. Minimum fields and relative dominance do not prove an unrestricted partition-to-sum optimum.')]
    partition_consumers=[e['id'] for e in data['implementations'] if e['function']=='partition_to_sum']
    for name,proofs,lower,scope in normalization_groups:
        required=['NPFormal.'+p for p in proofs]
        components.append(dict(id=name,evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
            lean_theorems=required,primitive_consumers=partition_consumers,
            implementation_consumers=['np.encodings.subset_sum','np.transforms.numeric.partition_to_sum'],
            applicable_contracts=['decision','exact','positive_uniform'],lower_bounds=lower,upper_bounds={},
            scope=scope,semantic_verification=True,exact_parameters_verified=True,
            relative_reference_dominance=name!='partition-normalization-and-ordinary-sum-map',full_primitive_optimality=False,full_route_optimality=False,
            strict_division_helper_minimum_proved=False,novelty='unestablished; standard normalization and field packing'))
    forward_groups=[
        ('single-anchor-retained-codec-minima',
         ['SingleAnchor.lowOrdinary','SingleAnchor.highOrdinary','SingleAnchor.identity_anchor_unique',
          'SingleAnchor.complement_anchor_unique','SingleAnchor.balanced_one_anchor_impossible',
          'SingleAnchor.low_payload_strict','SingleAnchor.high_payload_strict','SingleAnchor.empty_format_minimum'],
         ['decision','exact','positive_uniform'],{'balanced_positive_single_anchor':'cannot encode an existing source model with retained identity/complement tail'}, {},
         'Positive weights and fixed first-false anchor; tail decoder is identity or complement. An existing accepted source model forces the unique anchor to be the absolute imbalance, and unbalanced payload strictly improves the two-anchor reference. Empty true has the minimum empty positive-Partition format. A false source does not establish anchor uniqueness. These are codec/format bounds, not arbitrary-gadget or unrestricted reduction optima.'),
        ('zero-pair-admissible-base-frontier',
         ['ZeroSound.no_extra_models','ZeroSum.witnesses','ZeroSum.parameters','ZeroSum.mass_formula',
          'ZeroBounds.fields_bound','ZeroDominance.admissible_minimum','ZeroDominance.fields_optimum',
          'ZeroDominance.payload_optimum','ZeroDominance.reference_dominance'],
         ['decision','exact','positive_uniform'],{'admissible_base':'max(T,max(0,S-T))+1'},
         {'N':'n+z','target':'T+C*(2^z-1)','total':'S+2*C*(2^z-1)'},
         'Each indexed zero is replaced in source order by two equal positive binary tags and complementary witness bits. No extra ordinary models exist. The selected base and fields/payload are minimum among admissible bases strictly exceeding the signed residual radius in this pair class. This excludes other block encodings, context-specific gap certificates and arbitrary decoders.'),
        ('balanced-marker-dilation-minimum',
         ['BalancedMarkers.witnesses','BalancedMarkers.count_eq','BalancedMarkers.raw_count_division',
          'BalancedMarkers.parameters','BalancedMarkers.fields_minimum','BalancedMarkers.dilation_minimum',
          'BalancedMarkers.unscaled_exact_iff'],
         ['decision','exact','positive_uniform'],{'dilation':2},
         {'N':'n+2','weights':'1,1,d*a'},
         'Balanced positive source, two unit markers and common integer dilation d>=2. Exact ordinary witnesses and raw phase division are proved; d=2 minimizes fields and payload in this class. Unscaled exactness is characterized separately by a missing adjacent-weight model. This is not an efficient general gap recognizer or a global balanced-instance optimum.'),
        ('total-forward-partition-portfolio',
         ['PartitionForward.reduction','PartitionForward.witnesses','PartitionForward.count_eq',
          'PartitionForward.raw_recovery','PartitionForward.raw_division','ForwardCosts.polynomial_payload',
          'ForwardCosts.positive_reference_bound'],
         ['decision','exact','positive_uniform'],{},
         {'dense_payload_bound':'(2*n+2)*(4*n+bA+bT+2)'},
         'All declared nonnegative indexed Subset Sum sources, including empty, false and zero-weight free choices. The typed base policy composes positive expansion with a single unbalanced anchor or minimum-payload reference/parity balanced candidate. Both ordinary inverse maps, exact counts, output fields and a polynomial payload bound are proved. The registered default is the newer production-positive-partition-policy, which reuses this base outside the free-three branch; this base group has no direct production primitive consumer. The policy is not globally optimal.'),
        ('ordinary-partition-orientation-adapter',
         ['PartitionOrientation.factor_positive','PartitionOrientation.witnesses','PartitionOrientation.reduction',
          'PartitionForward.raw_recovery','PartitionForward.raw_division'],
         ['positive_uniform'],{}, {'factor':'1 if output.n=0 else 2'},
         'Actual normalized-model/phase to raw-model bijections handle both empty and nonempty positive Partition outputs. Positive nonempty cases strictly double and zero cases stay zero. Division recovers the original forward source count. A symmetry convention is not an exact raw-source count identity or a strict-factor size minimum.'),
        ('two-sided-counted-span-transport',
         ['CountedSpan.Span','CountedSpan.transWitnesses','CountedSpan.trans','CountedSpan.nonempty',
          'CountedSpan.count_balance','CountedSpan.count_recover','CountedSpan.ofExact',
          'CountedSpan.ofUniform','CountedSpan.compose'],
         ['decision','exact','positive_uniform'],{}, {},
         'Explicit ordinary witness bijection A*Fin(left) <-> B*Fin(right), both integer tags positive, with count balance and exact recovery. Mixed-radix composition uses the actual intermediate instance; exact and uniform-expansion contracts embed. Two-sided recovery also describes count contraction, but aggregate ratios alone do not supply a codec or a polynomial runtime theorem.'),
        ('free-three-positive-sum-field-frontier',
         ['PositiveSubsetOrder.weight_lt','SpernerFour.item_count_minimum',
          'LowTargetCounts.count_one','SmallOnes.item_field_minimum',
          'FreeThreeFrontier.target_field_minimum','FreeThreeFrontier.frontier_cover',
          'FreeThreeFrontier.five_attains','FreeThreeFrontier.one_hot_attains',
          'FreeThree.witnesses','FreeThreeOneHot.witnesses'],
         ['exact','positive_uniform'],{'positive_target_model_count':'8*q, any integer q>0'},
         {'exact_positive_uniform_pareto':[[5,2,2,12],[8,1,1,9]]},
         'Complete attained frontier for three free source bits in positive integer Subset Sum, coordinates (N,itemBits,targetBits,densePayload), with arbitrary target dimension/coefficients and any positive uniform multiplier. Both points attain q=1; no larger multiplier improves this frontier. Decision-only true-instance elimination is outside this counting claim. Raw numeric target, runtime/tag storage, nonnegative targets, arbitrary rational contraction and the compulsory strict-only frontier are excluded.'),
        ('materialized-numeric-replay-refinement',
         ['NumericTable.cache_eq','CachedNumeric.sumWitnesses','CachedNumeric.partitionWitnesses',
          'CachedNumeric.sum_count','CachedNumeric.partition_count','CachedNumeric.raw_count',
          'MaskColumns.count_eq'],
         ['decision','exact','positive_uniform'],{}, {},
         'Materialized coefficient arrays and direct bit-mask enumerations equal the extensional typed instance/predicate and canonical finite counts. Identity ordinary witness maps preserve exact and raw semantics. These reusable native-replay refinements prove correctness, not an asymptotic runtime or solver-performance result.')]
    for name,proofs,contracts,lower,upper,scope in forward_groups:
        required=['NPFormal.'+p for p in proofs]
        components.append(dict(id=name,evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
            lean_theorems=required,primitive_consumers=[],applicable_contracts=contracts,
            lower_bounds=lower,upper_bounds=upper,scope=scope,semantic_verification=True,
            exact_parameters_verified=name not in ('two-sided-counted-span-transport','materialized-numeric-replay-refinement'),
            relative_reference_dominance=name in ('single-anchor-retained-codec-minima','zero-pair-admissible-base-frontier','total-forward-partition-portfolio'),
            full_primitive_optimality=False,full_route_optimality=False,
            strict_division_helper_minimum_proved=False,novelty='unestablished; prior-art review required'))
    policy_proofs=['FreeThreePartition.freeWitnesses','FreeThreePartition.count_eight',
        'FreeThreePartition.raw_count_sixteen','FreeThreePartition.parameters',
        'FreeThreePartition.composed_reference_strict','PartitionPolicy.reduction','PartitionPolicy.count_eq',
        'PartitionPolicy.free_parameters','PartitionPolicy.free_payload_strict','PartitionPolicy.payload_dominance',
        'PartitionPolicy.polynomial_payload','PartitionPolicy.rawReduction','PartitionPolicy.raw_division',
        'PartitionVectors.scaled_choice','PartitionVectors.positive_parameters',
        'PartitionVectors.expanded_parameters','PartitionVectors.parameters','PartitionVectors.payload']
    required=['NPFormal.'+p for p in policy_proofs]
    forward_consumers=[e['id'] for e in data['implementations'] if e['function']=='sum_to_partition']
    components.append(dict(id='production-positive-partition-policy',
        evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
        lean_theorems=required,primitive_consumers=forward_consumers,
        implementation_consumers=['np.encodings.partition_forward','np.transforms.numeric.sum_to_partition'],
        applicable_contracts=['decision','exact','positive_uniform'],lower_bounds={},
        upper_bounds={'three_free':[7,2,14],'general_payload':'(2*n+2)*(4*n+bA+bT+2)'},
        scope='Actual default plan combines binary residual-radius tags, single anchors, the balanced payload selector and a direct three-free-bit target (1,1,2,2,2,3,3). Ordinary inverses, counts, one/two raw orientations, complete source-variable n/field/payload vectors and polynomial payload are proved. The direct point improves the composed (7,3,21) reference. Payload dominance against the paired binary portfolio is universal and legacy ternary comparisons are independently tested. The isolated payload minimum is recorded separately. Runtime and Python interpreter verification remain open.',
        semantic_verification=True,exact_parameters_verified=True,relative_reference_dominance=True,
        full_primitive_optimality=False,full_route_optimality=False,
        strict_division_helper_minimum_proved=False,novelty='unestablished; direct fixed-gadget candidate'))
    payload_proofs=['SubsetCoefficients.rawCount_eq','SubsetCoefficients.rawCount_perm',
        'PartitionPayload.normalized_uniform_minimum','PartitionPayload.raw_uniform_minimum',
        'PartitionPayload.raw_exact_minimum','PartitionPayload.raw_strict_minimum',
        'PartitionPayload.normalized_strict_minimum','PartitionPayload.rawExactWitnesses',
        'PartitionPayload.rawExact_count','PartitionPayload.rawStrictWitnesses',
        'FreeThreePartition.count_eight','FreeThreePartition.raw_count_sixteen',
        'PartitionPayload.normalizedStrictWitnesses','PartitionPayload.normalizedStrict_count',
        'PartitionPayload.decisionTrue_attains','PartitionPayload.registered_free_minimum']
    required=['NPFormal.'+p for p in payload_proofs]
    minima={'decision':0,'normalized_exact':14,'normalized_positive_uniform':14,
            'normalized_strict_uniform':16,'raw_exact':10,'raw_positive_uniform':10,
            'raw_strict_uniform':14}
    components.append(dict(id='free-three-partition-payload-minima',
        evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
        lean_theorems=required,primitive_consumers=forward_consumers,
        applicable_contracts=['decision','exact','positive_uniform'],
        lower_bounds=minima,upper_bounds=minima,
        scope='Fixed source of three indexed free bits and positive Partition targets. Dense item payload N*b with positive common unsigned width b. The proof allows arbitrary weights, dimensions and witness codecs. Raw and first-false normalized counts have separate exact and strict-factor minima, with checked attained codecs. The registered normalized branch attains its minimum under any witnessed positive uniform competitor. The two coordinates N and b are not individually minimized by this claim. Full transformation and route optimality remain open.',
        semantic_verification=True,exact_parameters_verified=True,relative_reference_dominance=False,
        full_primitive_optimality=False,full_route_optimality=False,
        strict_division_helper_minimum_proved=False,novelty='unestablished'))
    positional_proofs=['UnsignedRadix.injective','SelectedSums.occurrences','PositionalDigits.slack_iff',
        'PositionalDigits.slackBits_minimum','SatSubsetSum.choice_index','SatSubsetSum.slack_index',
        'SatSubsetSum.accepted_iff','SatSubsetSum.reduction','SatSubsetSum.count_eq','SatSubsetSum.parameters',
        'SatSubsetSum.field_bounds','SatSubsetSum.polynomial_payload']
    required=['NPFormal.'+p for p in positional_proofs]
    components.append(dict(id='sat-subset-sum-positional',
        evidence='kernel_checked_component' if current and set(required)<=audited else 'evidence_needs_refresh',
        lean_theorems=required,
        primitive_consumers=[e['id'] for e in data['implementations'] if e['function']=='sat_to_subset_sum'],
        applicable_contracts=['decision','exact'],lower_bounds={'uniform_binary_slack':'least q with k <= 2^q'},
        upper_bounds={'items':'2*n+m*q','bits_each':'max(1,(q+2)*(n+m))'},
        scope='Registered occurrence-count positional construction for ordinary declared CNF and its width-three restriction. Repeated literals, empty clauses, duplicates and unused declared variables are allowed. The ordinary output equality, both witness directions, exact count, field vector and polynomial payload are proved. The slack lower bound assumes a binary word covering the entire digit range. Alternative clause encodings, hypotheses restricting attainable deficits, whole reduction optimality and machine runtime remain open.',
        semantic_verification=True,exact_parameters_verified=True,relative_reference_dominance=False,
        full_primitive_optimality=False,full_route_optimality=False,
        strict_division_helper_minimum_proved=False,novelty='classical positional construction'))
    path_proofs=['NPFormal.PathCycleSemantics.reduction','NPFormal.PathCycleSemantics.count_eq',
        'NPFormal.PathCycleSemantics.parameters','NPFormal.PathCycleSemantics.directed_full',
        'NPFormal.PathCycleSemantics.undirected_full','NPFormal.PathCycleSemantics.admitted_count',
        'NPFormal.PathCycleSemantics.strict_factor_excluded']
    path_vectors={'directed':['n+1','m+2*n'],'undirected':['n+1','m+n']}
    components.append(dict(id='hamiltonian-path-fixed-attachments',
        evidence='kernel_checked_component' if current and set(path_proofs)<=audited else 'evidence_needs_refresh',
        lean_theorems=path_proofs,
        primitive_consumers=[e['id'] for e in data['implementations'] if e['function']=='path_to_cycle'
                             and not e.get('options', {}).get('endpoint_sensitive')],
        applicable_contracts=['decision','exact','positive_uniform'],
        lower_bounds=path_vectors,upper_bounds=path_vectors,
        small_parameters={'directed':[2,2],'undirected':[3,3]},
        scope='The nonconstant target retains the entire indexed graph and adds one root. For fixed root masks independent of input edges, simple chain probes force all directed incidences or undirected neighbors even for decision. Cutting a rooted cycle gives exactly the source paths admitted by its masks, with canonical orientation retained. Strict division is impossible on a positive source in the nonconstant one-root format even for graph-dependent masks. The tiny digon/triangle and their exact counts and sizes are separate. Broader graph formats remain open.',
        semantic_verification=True,exact_parameters_verified=True,
        full_primitive_optimality=False,full_route_optimality=False,
        strict_division_helper_minimum_proved=False))
    selected_proofs=['NPFormal.PathCycleSemantics.selectedReduction','NPFormal.PathCycleSemantics.selected_parameters',
        'NPFormal.PathCycleSemantics.selected_size_dominance','NPFormal.PathCycleSemantics.directed_detected_minimum',
        'NPFormal.PathCycleSemantics.undirected_detected_minimum']
    components.append(dict(id='hamiltonian-path-detected-attachments',
        evidence='kernel_checked_component' if current and set(selected_proofs)<=audited else 'evidence_needs_refresh',
        lean_theorems=selected_proofs,
        primitive_consumers=[e['id'] for e in data['implementations'] if e['function']=='path_to_cycle'
                             and e.get('options', {}).get('endpoint_sensitive')],
        applicable_contracts=['decision','exact'],
        lower_bounds={'both_directed_endpoints_detected':2,'undirected_two_leaves':2},
        upper_bounds={'directed':['n+1','m+|S|+|E|'],'undirected':['n+1','m+|S|']},
        parameter_definitions={'S':'selected start neighbors','E':'selected end neighbors'},
        scope='Registered endpoint-sensitive construction. On a positive source with detected start and end, or two undirected leaves, two incidences attain the one-root minimum among masks admitting a source path. The count-preserving selector weakly improves the universal attachment size for every instance. Other input-dependent masks and graph formats have separate optimality obligations.',
        semantic_verification=True,exact_parameters_verified=True,
        full_primitive_optimality=False,full_route_optimality=False,
        strict_division_helper_minimum_proved=False))
    decision_proofs=['NPFormal.DecisionPrefix.reduction','NPFormal.DecisionPrefix.rows_sound',
        'NPFormal.DecisionPrefix.parameters','NPFormal.DecisionPrefix.unequal_example',
        'NPFormal.DecisionPrefix.no_uniform_factor_example']
    components.append(dict(id='sat-three-decision-prefix',
        evidence='kernel_checked_component' if current and set(decision_proofs)<=audited else 'evidence_needs_refresh',
        lean_theorems=decision_proofs,primitive_consumers=['R02D'],
        applicable_contracts=['decision'],lower_bounds={},
        upper_bounds={'variables':'n+S','clauses':'m+S','occurrences':'L+2*S'},
        parameter_definitions={'S':'sum of max(0,len(clause)-3) over the source clauses'},
        scope='Actual fresh-ID forward prefix compiler, including arbitrary signs, repetitions, empty rows and unused declarations. Every target model restricts to a source model. The exact compiler supplies a canonical accepted extension. OR4 has 15 source and 24 target models, which exclude a uniform divisor. Size-optimum claims for separate isolated gadgets are tracked independently.',
        semantic_verification=True,exact_parameters_verified=True,
        full_primitive_optimality=False,full_route_optimality=False,
        strict_division_helper_minimum_proved=False))
    typed_proofs=['NPFormal.TypedCNF.formula_round_trip','NPFormal.TypedCNF.exactPrefix',
        'NPFormal.TypedCNF.exact_shape','NPFormal.TypedCNF.decisionPrefix','NPFormal.TypedCNF.inclusion',
        'NPFormal.TypedGraphRoutes.cycle_three_rows','NPFormal.TypedGraphRoutes.traversal_three_rows',
        'NPFormal.TypedGraphRoutes.traversal_sum_factor','NPFormal.TypedGraphRoutes.cycleThreeOf']
    components.append(dict(id='typed-width-three-endpoints',
        evidence='kernel_checked_component' if current and set(typed_proofs)<=audited else 'evidence_needs_refresh',
        lean_theorems=typed_proofs,
        primitive_consumers=['R02P','R02D','R03']+[e['id'] for e in data['implementations']
            if e['function']=='cycle_to_cnf' and e.get('options',{}).get('width_three')],
        applicable_contracts=['decision','exact','positive_uniform'],lower_bounds={},upper_bounds={},
        scope='The finite-width 3SAT endpoint preserves emitted clause order, declared variable IDs, exact prefix witnesses and the traversal multiplicity. Typed registered routes compose through this endpoint with numeric maps.',
        semantic_verification=True,exact_parameters_verified=True,
        full_primitive_optimality=False,full_route_optimality=False,
        strict_division_helper_minimum_proved=False))
    csp_backends = [r['id'] for r in data['implementations'] if r['function'] == 'csp_to_cnf']
    table_components = [
        ('typed-sat-to-table-prefix',
         ['CSPPrefix.reduction','CSPPrefix.output_bounds','CSPPrefixTables.shape',
          'CSPPrefixNormal.output_normalized','TableTyping.satToCSP','TableTyping.threeToCSP'],
         ['C06-sat','C06-3sat'], ['decision','exact'], {},
         'The registered prefix compiler has an exact typed witness map. The declaration count, table count, Boolean domains and maximum arity are proved.',
         ['n','c','domain_sizes','r_max_upper_bound']),
        ('typed-binary-table-endpoints',
         ['FiniteDomainTables.labelCodes','HiddenTableCodec.tuplesAt_length',
          'HiddenTableLayout.witnesses','HiddenTableLayout.parameters','HiddenTableLayout.column_tuple_count',
          'HiddenAccounting.output_payload','OrderedHidden.reduction','TableTyping.toBinary','TableTyping.toFinite'],
         ['C07','C08'], ['decision','exact'], {},
         'The typed codec agrees with the registered order of constraints and tuples. One row index per wide table supplies the ordinary witness bijection. Emitted label lists, index/count vectors and their serialized payload are checked.',
         ['n','c','domain_sizes','table_scopes','table_tuple_counts','payload','r_max_upper_bound']),
        ('typed-table-cnf-backend',
         ['CSPCNF.finiteSAT','CSPCNF.finite3SAT','CSPCNF.binarySAT','CSPCNF.binary3SAT',
          'CSPCNFCosts.output_source_parameters','CSPCNF.narrow','TableLabels.full_table'],
         csp_backends, ['decision','exact'], {},
         'Normalized finite and binary table instances have ordinary one-hot witness bijections to the two registered CNF layouts, including empty domains, empty tables and full-table elimination. Closed clause/occurrence/variable formulas use only source domain sizes and table shapes.',
         ['N','M','L','width_three_bound']),
        ('one-hot-no-helper-minima',
         ['OneHotBounds.lower_bounds','OneHotBounds.pairwise_optimal',
          'OneHotBounds.factor_one','OneHotTables.domain_cost'],
         csp_backends, ['decision','exact'],
         {'clauses':'1+d*(d-1)/2','occurrences':'d+2*(d*(d-1)/2)'},
         'Independent exactly-one check of a retained d-bit one-hot block. Arbitrary signed and repeated literals are allowed. The zero word requires one clause mentioning every coordinate. Each two-true word requires its own clause with two negative literals. The bounds are simultaneous and attained by the pairwise domain layout. A positive block has exactly d models and excludes strict division. Extra variables and cross-block clauses are outside the class.',
         []),
        ('boolean-table-projection-minima',
         ['BooleanTables.arity_minimum','BooleanTables.retained_tuple_minimum',
          'BooleanTables.or_table_correct','BooleanTables.or_table_parameters'],
         [], ['decision','exact'], {'projected_boolean_or3_arity':3,'retained_ternary_or3_tuples':7},
         'Projected Boolean tables require width three for OR3. A three-retained-variable instance with no hidden variables needs a seven-tuple table. The ordinary OR table attains the two coordinates.',
         []),
        ('one-hidden-or-star-minima',
         ['FirstTrueStar.decision_minimum','FirstTrueStar.uniform_minimum',
          'FirstTrueStar.decision_arbitrary_tuples','FirstTrueStar.uniform_arbitrary_tuples',
          'FirstTrueStar.exactWitnesses','FirstTrueStar.cloneWitnesses',
          'FirstTrueStar.cloned_tuple_count','FirstTrueStar.separated_minimum'],
         [], ['decision','exact','positive_uniform'],
         {'hidden_labels_decision_exact':'k','hidden_labels_uniform':'k*q',
          'tuples':'q*(k*k+k*(k-1)/2)'},
         'One hidden variable and independent binary port tables of arbitrary hidden-domain size. One-true words force the label lower bound and the baseline tuple budget. Two-true words force additional distinct tuples even when extra labels are available. First-true labels attain both bounds. Clones have a known divisor and are a larger reference for exact counting.',
         [])]
    for key, names, consumers, contracts, bounds, scope, parameters in table_components:
        theorems = ['NPFormal.'+name for name in names]
        components.append(dict(id=key,
            evidence='kernel_checked_component' if current and set(theorems)<=audited else 'evidence_needs_refresh',
            lean_theorems=theorems,primitive_consumers=consumers,applicable_contracts=contracts,
            lower_bounds=bounds,upper_bounds=bounds,scope=scope,
            semantic_verification=bool(consumers) and key!='one-hot-no-helper-minima',
            exact_parameters_verified=False,verified_parameters=parameters,
            full_primitive_optimality=False,full_route_optimality=False,
            strict_division_helper_minimum_proved=False))
    subset_backends = [r['id'] for r in data['implementations'] if r['function'] == 'subset_to_cnf']
    subset_components = [
        dict(id='typed-graph-subset-cnf',
             lean_theorems=['ResolvedSubsetCardinality.reduction','ResolvedSubsetCardinality.three',
                            'ResolvedSubsetCardinality.count_eq','ResolvedSubsetCardinality.parameters'],
             applicable_contracts=['decision','exact'], lower_bounds={}, upper_bounds={},
             scope='All signed thresholds for clique, independent set and vertex cover, with ordinary '
                   'labelled subset witnesses. The bounded stages share the exact word addition and comparator. '
                   'The formula covers the false, extreme, active cardinality and inactive cardinality cases.',
             semantic_verification=True, exact_parameters_verified=True,
             verified_parameters=['N','M','L','k']),
        dict(id='resolved-graph-subset-cnf-minima',
             lean_theorems=['ResolvedSubsetCardinality.extreme_minimum',
                            'ResolvedSubsetCardinality.strict_positive_requires_variable',
                            'ResolvedSubsetCardinality.dominates_reference','ResolvedSubsetCardinality.strictly_smaller'],
             applicable_contracts=['decision','exact','positive_uniform'],
             lower_bounds={'unsatisfiable':[0,1,0,0],'one_source_model_exact':[0,0,0,0],
                           'one_source_model_strict_minimum_variables':1},
             upper_bounds={'unsatisfiable':[0,1,0,0],'one_source_model_exact':[0,0,0,0]},
             scope='Zero cardinality cap determines the only possible original word. With no conflicts the '
                   'zero-variable empty CNF is attainable. With a conflict the zero-variable empty clause is '
                   'attainable. These are all-CNF coordinate minima on that resolved slice. Any strict divisor '
                   'on a one-solution source requires at least one target bit, so retaining it cannot save size.',
             semantic_verification=True, exact_parameters_verified=False,
             verified_parameters=['N','M','L','k'], relative_reference_dominance=True),
    ]
    for component in subset_components:
        names = ['NPFormal.'+name for name in component['lean_theorems']]
        components.append(dict(component, lean_theorems=names, primitive_consumers=subset_backends,
            evidence='kernel_checked_component' if current and set(names)<=audited else 'evidence_needs_refresh',
            full_primitive_optimality=False, full_route_optimality=False,
            strict_division_helper_minimum_proved=False))
    map_components = [
        ('typed-csp-to-graph-maps', 'GM05E-',
         ['OrderedGraphMap.finite', 'OrderedGraphMap.binary', 'OrderedGraphMap.count_eq',
          'OrderedGraphSizes.closed_active_vector', 'OrderedGraphSizes.emitted_false', 'OrderedGraphSizes.emitted_small'],
         ['decision', 'exact'], {}, {}, ['n_G', 'm_G', 'n_H', 'm_H'],
         'Ordinary labelled witness bijections to all three graph-mapping endpoints, with four structural '
         'sizes proved for the active, local-false and zero- or one-block branches.'),
        ('ordered-graph-attachment-minimum', 'GM05E-',
         ['OrderedAttachments.separated_starts_minimum', 'OrderedGraphSizes.layout_minimum',
          'OrderedGraphSizes.reference_dominance', 'OrderedGraphSizes.closed_active_vector'],
         ['decision', 'exact'], {'anchor_vertices': '3+tau(n+T(tau(c_active)))'},
         {'anchor_vertices': '3+tau(n+T(tau(c_active)))'}, ['n_G', 'm_G', 'n_H', 'm_H'],
         'The same candidate blocks and incidence arcs use one directed anchor path and distinct '
         'two-attachment pairs with gap at least three and separated variable/table starts. All four '
         'size coordinates are minimized together in this class.'),
        ('factorial-csp-to-graph-maps', 'GM05F-',
         ['GraphMapData.factorialFinite', 'GraphMapData.factorialBinary', 'GraphMapData.binary_factor',
          'CompactGraphMap.factor', 'PermutationRanks.rank', 'OrderedGraphSizes.factorial_vertex_savings',
          'CompactEdgeArithmetic.live_emitted', 'CompactEdgeArithmetic.false_emitted',
          'CompactEdgeArithmetic.binary_emitted', 'CompactEdgeArithmetic.comparison'],
         ['decision', 'positive_uniform'], {}, {}, ['n_G', 'm_G', 'n_H', 'm_H'],
         'The same six source/target combinations use a complete pattern and factorial rank tags. '
         'The divisor is strictly greater than one on live inputs with at least two blocks, where both '
         'vertex orders decrease. Closed counts for both graphs include the retained compatibility edges. '
         'The componentwise comparison on this branch reduces to the two edge inequalities.'),
        ('graph-map-false-format-minimum', 'GM05E-',
         ['GraphMapSizes.false_vertex_minimum', 'OrderedGraphSizes.emitted_false'],
         ['decision', 'exact', 'positive_uniform'], {'n_G': 1}, {'n_G': 1, 'n_H': 0}, ['n_G', 'n_H'],
         'Every false instance needs a nonempty pattern in all three modes. An empty host attains '
         'both order minima at once. The exact adapter emits this format on a checked local contradiction.'),
        ('typed-graph-maps-to-binary-csp', 'GM06-',
         ['GraphMapTables.toBinary', 'GraphMapTables.valid_iff', 'GraphMapTables.table_shapes'],
         ['decision', 'exact'], {}, {}, ['n', 'domain_lengths', 'table_scopes', 'tuple_lengths'],
         'Ordinary labelled mappings are in bijection with binary-table witnesses. Full tables '
         'may be omitted, and induced mode checks nonedges as well as required edges.'),
    ]
    for key, prefix, names, contracts, lower, upper, parameters, scope in map_components:
        theorems = ['NPFormal.'+name for name in names]
        components.append(dict(id=key, lean_theorems=theorems,
            evidence='kernel_checked_component' if current and set(theorems)<=audited else 'evidence_needs_refresh',
            primitive_consumers=[row['id'] for row in data['implementations'] if row['id'].startswith(prefix)],
            applicable_contracts=contracts, lower_bounds=lower, upper_bounds=upper, scope=scope,
            verified_parameters=parameters,
            exact_parameters_verified=key in ('typed-csp-to-graph-maps', 'factorial-csp-to-graph-maps'),
            semantic_verification=True,
            full_primitive_optimality=False, full_route_optimality=False,
            strict_division_helper_minimum_proved=False))
    from np.formal.check_graph_map_cnf import VARIANTS
    for target, domain, relation, reduction, sizes in VARIANTS:
        theorems = [f'NPFormal.{name}' for name in (reduction, sizes)]
        consumers = [row['id'] for row in data['implementations']
                     if row['id'].startswith('GM07-') and row['id'].endswith(f'-{target}-{domain}-{relation}')]
        if domain == 'binary':
            key = f'graph-map-{target}-{domain}-{relation}'
            theorems += ['NPFormal.BinaryPlanSizes.source_vector','NPFormal.BinaryPlanRows.selected_not_strictly_dominated']
            scope = ('Binary label words use auxiliary-free unsigned bounds. Each independently compiled pair '
                     'selects a nondominated vector among the two implemented mismatch and support-gate formats '
                     'on the helper, clause and occurrence coordinates.')
        elif relation == 'supports':
            key = f'graph-map-{target}-{domain}-one-hot-supports'
            theorems.append('NPFormal.GraphMapSupportRows.cell_size')
            scope = ('The one-hot support policy and its forbidden-pair fallback have exact costs and '
                     'ordinary witness maps. The support table adds one defined AND output per allowed pair.')
        else:
            key = f'graph-map-{target}-{domain}-one-hot'
            theorems.append('NPFormal.GraphMapOneHotCosts.local_exclusion_minimum')
            scope = ('Each forbidden ordered host pair requires one binary exclusion when that pair is '
                     'compiled independently over its two one-hot blocks using binary exclusions.')
            if domain == 'direct':
                theorems.append('NPFormal.OneHotBounds.pairwise_optimal')
                scope += ' Each helper-free one-hot domain attains the local clause and occurrence minima.'
        scope += ' The actual emitted CNFs have ordinary witness bijections and exact parameters.'
        components.append(dict(id=key, lean_theorems=theorems,
            evidence='kernel_checked_component' if current and set(theorems)<=audited else 'evidence_needs_refresh',
            primitive_consumers=consumers, applicable_contracts=['decision', 'exact'],
            lower_bounds={}, upper_bounds={}, scope=scope,
            verified_parameters=['N','M','L','k'], exact_parameters_verified=True,
            semantic_verification=True, full_primitive_optimality=False, full_route_optimality=False,
            strict_division_helper_minimum_proved=False))
    subset_destinations = (
        ('sat-to-independent-tuples', ['S01'],
         ['SatIndependentSet.reduction','SatIndependentSet.count_eq','SatIndependentSet.emitted',
          'SatIndependentSet.expected_closed'], ['decision','exact'],
         ['n_v','m_e','k','b_k','vertex_id_bits','witness_bits'],
         'Ordinary SAT witnesses select one assignment and one local tuple per block. Closed size formulas '
         'use the normalized clause widths. The registered layout uses complete tuples.'),
        ('indexed-packing-to-independent', ['SM01'],
         ['SetPackingBridge.toIndependent','SetPackingBridge.intersection_parameters',
          'SetPackingBridge.fixed_rows_intersection_edges'], ['decision','exact'],
         ['n_v','m_e','k','b_k','vertex_id_bits','witness_bits'],
         'Indexed rows give graph vertices and nonempty intersections give edges. The identity witness '
         'map preserves all signed thresholds and the distinct positions of duplicate or empty rows. '
         'The fixed-row zero-threshold witness relation forces the destination edge count.'),
        ('independent-to-indexed-packing', ['SM02'],
         ['SetPackingBridge.toPacking','SetPackingBridge.incidence_parameters',
          'SetPackingBridge.fixed_rows_packing_minimum','SetPackingBridge.triangle_free_minimum'], ['decision','exact'],
         ['u','t','I','s_max','n_empty','f_max','element_id_bits','set_id_bits','witness_bits','k','b_k'],
         'The edge-incidence compiler is an ordinary witness bijection. For exact pair conflicts with '
         'fixed indexed rows, it attains the universe and incidence minima when each element occurs at '
         'most twice. For triangle-free graphs, pair faithfulness itself forces that restriction.'),
        ('minimum-local-or-clause-graphs', [],
         ['OrCubeBounds.decision_size_optimum','OrCubeBounds.prefix_uniform','OrCubeBounds.uniform_size_optimum'],
         ['decision','exact','positive_uniform'], ['clause_vertices','clause_edges'],
         'Local OR gadgets retain variable pairs and separate clause cliques. The first-true construction '
         'attains the uniform vertex and edge minima for each positive local multiplicity, with exact '
         'parsimony at one. The decision-only gadget is separately optimal in this class.'),
    )
    for key, consumers, names, contracts, parameters, scope in subset_destinations:
        theorems = ['NPFormal.'+name for name in names]
        components.append(dict(id=key, lean_theorems=theorems,
            evidence='kernel_checked_component' if current and set(theorems)<=audited else 'evidence_needs_refresh',
            primitive_consumers=consumers, applicable_contracts=contracts, lower_bounds={}, upper_bounds={},
            scope=scope, verified_parameters=parameters, exact_parameters_verified=True,
            semantic_verification=True, full_primitive_optimality=False, full_route_optimality=False,
            strict_division_helper_minimum_proved=False))
    cover_encoders = [entry['id'] for entry in data['implementations'] if entry['function']=='exact_cover_to_cnf']
    cover_components = (
        ('exact-cover-private-agreement', ['X01'],
         ['SatExactCover.witnesses','PrivateColumnBounds.minimum'],
         'Fix the variable and tuple row blocks. A live occurrence needs at least one independent '
         'agreement column and at least the incidences of the cheaper orientation. The one-column '
         'layout attains the bound. X01 uses the two-port witness layout.'),
        ('exact-cover-separated-ilp-columns', ['X03'],
         ['IndexedExactCover.toILP','IndexedExactCover.emitted','PrivateColumnILPMinimum.fields',
          'CompactCoverILP.emitted_live','CompactCoverILP.dominates_reference'],
         'Keep the row variables and enforce each incidence column with a separate inequality group. '
         'The zero, unit and pair probes force the local row, nonzero and signed-width minima. The '
         'compact layout attains these coordinates for positive frequencies.'),
        ('exact-cover-one-hot-cnf-columns', cover_encoders,
         ['ExactCoverCNF.witnesses','ExactCoverCNF.emitted','ExactCoverCNF.raw_minimum',
          'ExactCoverCNF.auto_total_counts'],
         'Each independently compiled exactly-one column has a unique extension. With no helpers, '
         'the raw form attains the minimum clauses and occurrences. The automatic raw policy '
         'minimizes those two coordinates over the direct and terminal-three choices.'),
        ('exact-cover-rectangular-column-comparison', [],
         ['OneHotProductCNF.witnesses','OneHotProductCNF.sizes','OneHotProductThreshold.exists_improvement'],
         'The rectangular selector preserves ordinary witnesses. For every frequency at least 75 '
         'some rectangle is strictly smaller than the terminal-three sequential block on helpers, '
         'clauses and literal occurrences. The alternative is a local prototype.'),
    )
    for key, consumers, names, scope in cover_components:
        theorems = ['NPFormal.'+name for name in names]
        components.append(dict(id=key, lean_theorems=theorems,
            evidence='kernel_checked_component' if current and set(theorems)<=audited else 'evidence_needs_refresh',
            primitive_consumers=consumers, applicable_contracts=['decision','exact'], scope=scope,
            lower_bounds={}, upper_bounds={}, full_primitive_optimality=False, full_route_optimality=False,
            strict_division_helper_minimum_proved=False))
    for c in components:
        if c['id'] in ('single-anchor-retained-codec-minima','zero-pair-admissible-base-frontier',
                       'balanced-marker-dilation-minimum','ordinary-partition-orientation-adapter'):
            c['primitive_consumers']=forward_consumers
    result=dict(current=bool(current),audited_declarations=len(audited),components=components,
        reusable_modules=['RepresentationChecker','CatalogueBridge','BitCodes','CanonicalColumns','TemplateBridge','Composition','PrivateBlocks','LayoutCosts','WidthObstruction','CountCubes','CNFDensity','ThreeClauseSpectrum','ORFamilyBounds','ORFamily','CountedProjection','SupportCompression','ModelSuccessor','ORRecurrence','CNFCubes','UnitElimination','OR4Optimality','FiniteRegions','ClauseCompatibility','ClauseSignatures','CNFFreeBit','OR5Optimality','FourSetCuts','CNFDisjoint','CNFComponentBounds','FourBinaryClauses','MinimalCores','FiniteCores','RetainedCores','OR4CoreBounds','MonotoneFibers','UniformPorts','OR4CoreGeometry','PrivateUnit','CoreCapacity','OR4Occurrence','OR4Witnesses','PrivateLayout','FlatPadding','OR4Compiler','PermutationMatrix','FiniteCNF','HamiltonianMatrix','HamiltonianEncoding','FinitePairCounts','ClauseCosts','HamiltonianBounds','CyclicPositions','InvolutionNormalization','TraversalSymmetry','FiniteGraphCounts','BidirectedHamiltonian','HamiltonianVariants','TraversalNeighbors','SplitPathGraph','SplitPathContraction','DirectedSplit','TwoPortObstruction','UniformCycleTemplate','FiniteEdgeCodes','TemplateEdgeCounts','TemplateCostBounds','SymmetricGraphs','WeightedCosts','BinaryWidths','WeightedTours','HamiltonianCosts','SignedWidths','GraphComplements','VertexSubsets','SubsetDuality','SubsetBounds','SubsetSignatures','IntegerSums','FiniteResolution','SignedFields','BinaryILP','UnorderedConstraints','SubsetRows','SubsetKernels','SubsetILP','SubsetRowBounds','ILPCosts','SubsetILPBounds','BooleanSwitch','FiniteSelections','FiniteBooleanCounts','SubsetSwitch','SubsetFieldWidths','SubsetPolarity','SubsetPolarityBounds','CardinalityPolarity','SubsetPolaritySelection','SubsetGreedy','CheckedPolarity','SubsetMaskBounds','SubsetChecked','CliquePartitionCertificate','ILPCountBounds','SubsetOR','RowNormalization','WeightedClause','RowClauseBridge','OrdinaryCNF','ClausalFrontend','WeightedRowCosts'],
        verification='formal/verification.json',
        interpretation='Shared scoped lower bounds, semantic/count adapters and their consumers; no full-grid or unrestricted encoding optimality follows.')
    result['reusable_modules'] += ['WitnessCover','BoundedCatalogue','FullAdderCell','FullAdderBounds']
    result['reusable_modules'] += ['FunctionalBlocks','HalfAdderCell','HalfAdderBounds']
    result['reusable_modules'] += ['BooleanCells','WordCircuits','GuardedPrograms','ConstantComparison','ArithmeticCircuits','MemoizedPrograms']
    result['reusable_modules'] += ['WeightedWords','WeightedRows','PrefixClauses','ArithmeticRow','MixedBlocks','ClausePrograms','HybridCompiler','OrdinaryPadding','ILPFrontend','ILPSizeBounds']
    result['reusable_modules'] += ['MajorityClosure','CountedFibers','CellWidths','CellWidthCodecs']
    result['reusable_modules'] += ['SeededWords','SeededRows']
    result['reusable_modules'] += ['CNFSlices','FiniteCNFSlices','IsolatedModels','ParityCensus',
        'ParityRelations','ParitySlices','ParityCostBounds','ParitySumCell','ParityBounds','SumBit','ParityNative']
    result['reusable_modules'] += ['ModularWords','WordBackends','WeightedAccumulator','AccumulatorRows']
    result['reusable_modules'] += ['MixedCore','RowBackends','MixedBackend','HybridCore','HybridBackend','ILPCore','ILPBackend','ArithmeticDomain','ModularILP','ModularILPCosts','ProjectedCatalogue','TwoBitAddition']
    result['reusable_modules'] += ['LinearPairs','NumericILP','ProjectedILP']
    result['reusable_modules'] += ['ProjectedILPFields','ProjectedILPNarrow','ProjectedILPFrontier',
        'UnitRHSEqualityCore','UnitRHSEquality','ILPFreeBit','UnitRHSStrict']
    result['reusable_modules'] += ['PartitionCore','PartitionSum','UnsignedFields','SumNormalize','SumResolve','PartitionPacked']
    promoted=json.loads((ROOT/'formal/numeric_promotion.json').read_text(encoding='utf-8'))
    result['reusable_modules'] += ['.'.join(Path(r['destination']).with_suffix('').parts[1:]) for r in promoted['modules']]
    result['reusable_modules'] += ['Numeric.FreeThreePartitionCore','Numeric.FreeThreePartition',
        'Numeric.PartitionPolicy','Numeric.PartitionVectors']
    result['reusable_modules'] += ['Numeric.SelectedSums','Numeric.SubsetCoefficients',
        'Numeric.PartitionPayloadSpectrum','Numeric.PartitionPayloadBounds','Numeric.PartitionPayloadAttainment',
        'Numeric.UnsignedRadix','Numeric.PositionalDigits','Numeric.SatDigitWitnesses',
        'Numeric.SatSubsetSum','Numeric.SatSubsetCosts']
    result['reusable_modules'] += ['ReductionRoute','Numeric.NumericRoutes','Numeric.RegisteredNumericRoutes']
    result['reusable_modules'] += ['Hamiltonian.RootedPermutation','Hamiltonian.PathCycleSemantics',
        'Hamiltonian.PathCycleConstants','Hamiltonian.PathCycleMasks','Hamiltonian.PathCycleCosts',
        'Hamiltonian.PathCycleProbes','DecisionPrefix','Numeric.NumericRouteBounds',
        'Numeric.MixedRadix','Numeric.RadixWidths','Numeric.RadixOrder']
    route_ids=report.get('numeric_routes_proved',[]) if current else []
    result['numeric_route_semantics']=dict(
        current=bool(route_ids),
        exact_routes=route_ids,
        full_route_optimality=False,
        scope='Witness bijections for registry-matched numeric routes and output-dependent '
              'count recovery for the separate raw SAT-to-Partition adapter.',
        document='NUMERIC_ROUTES.md')
    graph_routes=report.get('graph_routes_proved',[]) if current else []
    result['graph_route_semantics']=dict(
        current=bool(graph_routes), exact_routes=graph_routes,
        full_route_optimality=False,
        scope='Registered exact cycle-to-numeric routes, typed width-three adapters and tested '
              'explicit positive-division traversal compositions.',
        document='NUMERIC_ROUTES.md')
    csp_routes=report.get('csp_routes_proved',[]) if current else []
    result['csp_route_semantics']=dict(
        current=bool(csp_routes),exact_routes=csp_routes,
        exact_primitives=report.get('csp_typed_primitives',[]) if current else [],
        full_route_optimality=False,
        scope='Registered exact compositions through normalized finite-table and binary-table endpoints.',
        document='research/finite_tables/README.md')
    subset_routes=report.get('subset_routes_proved',[]) if current else []
    result['subset_route_semantics']=dict(
        current=bool(subset_routes),exact_routes=subset_routes,
        exact_primitives=report.get('subset_cnf_typed_primitives',[]) if current else [],
        full_route_optimality=False,
        scope='Exact graph-subset routes through the 3SAT backend and typed numeric or CSP endpoints.',
        document='SUBSET_DUALITY.md')
    destinations=report.get('subset_destination_routes_proved',[]) if current else []
    result['subset_destination_route_semantics']=dict(
        current=bool(destinations),exact_routes=destinations,
        exact_primitives=report.get('subset_destination_typed_primitives',[]) if current else [],
        full_route_optimality=False,
        scope='Exact compositions through the SAT-to-independent-set and indexed packing bridges.',
        document='SET_MATCHING.md')
    cover_routes=report.get('exact_cover_routes_proved',[]) if current else []
    cover_frontends=report.get('exact_cover_frontend_cross_language') if current else None
    cover_indexed=report.get('indexed_cover_cross_language') if current else None
    result['exact_cover_route_semantics']=dict(
        current=bool(cover_indexed),exact_routes=cover_routes,
        exact_primitives=(['X01','X03'] if cover_indexed else [])+(cover_encoders if cover_frontends else []),
        full_route_optimality=False,
        scope='Typed exact indexed-cover transformations and parameter equations for the covered layouts.',
        document='research/exact_cover_columns/README.md')
    map_routes=report.get('graph_map_routes_proved',[]) if current else []
    result['graph_map_route_semantics']=dict(
        current=bool(map_routes), exact_routes=map_routes,
        exact_primitives=report.get('graph_map_typed_primitives',[]) if current else [],
        uniform_primitives=report.get('graph_map_factorial_primitives',{}) if current else {},
        cnf_primitives=report.get('graph_map_cnf_primitives',{}) if current else {},
        full_route_optimality=False,
        scope='Exact typed graph-mapping compositions and direct graph maps with checked factorial recovery.',
        document='GRAPH_MAPS.md')
    result['reusable_modules'] += ['GraphMap.'+path.stem
        for path in sorted((ROOT/'formal/NPFormal/GraphMap').glob('*.lean'))]
    result['reusable_modules'] += ['OrientedEdgeCounts','CSP.TerminalOneHot','CSP.OneHotPrograms']
    result['reusable_modules'] += ['UnsignedBoundClauses','LoweredBlocks','MultiInputOr',
        'CSP.MatchSupportPrograms','CSP.MatchSupportCosts','CSP.PairSupportWidths']
    result['reusable_modules'] += ['TypedCNF','Hamiltonian.TypedGraphRoutes','Hamiltonian.RegisteredGraphRoutes',
        'Hamiltonian.PathCycleSelector','Numeric.PositivePartitionCodec']
    result['reusable_modules'] += ['GridSelection','CSP.BooleanTables','CSP.ScopedTables','CSP.FiniteDomainTables',
        'CSP.CSPPrefix','CSP.CSPPrefixTables','CSP.CSPPrefixNormal','CSP.HiddenTableCodec',
        'CSP.HiddenTableLayout','CSP.TableEndpoints','CSP.FirstTrueStar','CSP.StarTupleBounds',
        'CSP.SeparatedStar','CSP.StarTupleGeneral','CSP.SequentialSlots','CSP.OneHotTables',
        'CSP.OneHotBounds','CSP.TableLabels','CSP.TableSupports','CSP.TableScript','CSP.CSPCNF',
        'CSP.CSPCNFCosts','CSP.OrderedHidden','CSP.HiddenAccounting','CSP.TableTyping','CSP.RegisteredCSPRoutes']
    result['reusable_modules'] += ['GraphSubset.'+path.stem
        for path in sorted((ROOT/'formal/NPFormal/GraphSubset').glob('*.lean'))]
    result['reusable_modules'] += ['ExactCover.'+path.stem
        for path in sorted((ROOT/'formal/NPFormal/ExactCover').glob('*.lean'))]
    result['reusable_modules'] += ['CSP.VariableOneHot','CSP.OneHotProduct','CSP.OneHotProductRows',
        'CSP.OneHotProductCNF','CSP.OneHotProductThreshold']
    result['components'].extend(graph_deletion_components(data))
    result['components'].extend(hamiltonian_arc_components(data))
    result['components'].extend(hamiltonian_path_components(data))
    result['components'].extend(hamiltonian_cycle_destination_components(data))
    result['components'].extend(fixed_hamiltonian_path_cycle_components(data))
    result['components'].extend(native_hamiltonian_path_components(data))
    result['components'].extend(set_cover_components(data))
    result['components'].extend(domination_components(data))
    result['components'].extend(coverage_deletion_components(data))
    result['components'].extend(registered_deletion_components(data))
    result['components'].extend(cover_to_directed_components(data))
    result['components'].extend(registered_matching_components(data))
    result['components'].extend(matching_ilp_components(data))
    result['components'].extend(clique_partition_components(data))
    result['components'].extend(clique_partition_cnf_components(data))
    result['components'].extend(mixed_radix_components(data))
    result['components'].extend(raw_coloring_cnf_components(data))
    result['components'].extend(normalized_color_route_components(data))
    result['components'].extend(hamiltonian_path_verifier_components(data))
    result['components'].extend(long_walk_cnf_components(data))
    result['components'].extend(registered_walk_components(data))
    result['components'].extend(ranked_choice_components())
    result['components'].extend(registered_sm10_components(data))
    result['components'].extend(registered_circuit_components(data))
    result['components'].extend(pseudo_boolean_components(data))
    result['components'].extend(sat_ilp_components(data))
    result['components'].extend(hamiltonian_port_components(data))
    result['components'].extend(sat_hamiltonian_components(data))
    result['components'].extend(quadratic_components(data))
    result['components'].extend(sat_qubo_components(data))
    result['components'].extend(sat_cut_components(data))
    result['components'].extend(cut_components(data))
    result['components'].extend(maxsat_components(data))
    result['components'].extend(maxsat_outgoing_components(data))
    result['components'].extend(tsp_outgoing_components(data))
    result['components'].extend(ranked_counted_components(data))
    result['components'].extend(x3c_packing_components(data))
    result['components'].extend(shape_adapter_components(data))
    result['components'].extend(steiner_components(data))
    result['components'].extend(color_table_components(data))
    result['components'].extend(list_precolor_components(data))
    result['components'].extend(sat_palette_components(data))
    result['components'].extend(triple_components(data))
    result['components'].extend(nae_reverse_components(data))
    result['components'].extend(positive_nae_components(data))
    result['components'].extend(exact_one_reverse_components(data))
    result['components'].extend(positive_exact_one_components(data))
    result['components'].extend(maxsat_frontier_components(data, result['components']))
    result['components'].extend(terminal_port_components(data, result['components']))
    result['components'].extend(witness_width_components(data))
    result['components'].extend(paired_cover_components(data, result['components']))
    result['components'].extend(deletion_choice_components(data, result['components']))
    result['components'].extend(matching_choice_components(data, result['components']))
    result['components'].extend(positive_bank_components(data, result['components']))
    result['components'].extend(layered_map_components(data, result))
    result['components'].extend(color_path_components(data, result))
    result['components'].extend(subset_choice_components(data, result))
    result['components'].extend(clause_table_components(data, result))
    result['components'].extend(table_support_components(data, result))
    result['components'].extend(cover_tile_components(data, result))
    result['components'].extend(steiner_rank_components(data, result))
    result['components'].extend(nae_fiber_components(data, result))
    result['components'].extend(nae_alias_components(data, result))
    from .atlas_routes import components as atlas_route_components
    result['components'].extend(atlas_route_components(data))
    return result
