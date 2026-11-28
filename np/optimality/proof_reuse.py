"""Attach current, scoped Lean evidence to shared optimality components.

A local theorem never upgrades a primitive or composed cell to global optimality.
"""
import hashlib
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]


def formal_components(data):
    path=ROOT/'formal/verification.json'
    if not path.is_file():return dict(current=False,reason='No compiled Lean evidence',components=[])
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
        primitive_consumers=[e['id'] for e in data['implementations'] if e['function']=='path_to_cycle'],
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
        lean_theorems=selected_proofs,primitive_consumers=[],applicable_contracts=['decision','exact'],
        lower_bounds={'both_directed_endpoints_detected':2,'undirected_two_leaves':2},
        upper_bounds={'directed':['n+1','m+|S|+|E|'],'undirected':['n+1','m+|S|']},
        parameter_definitions={'S':'selected start neighbors','E':'selected end neighbors'},
        scope='Endpoint-sensitive research candidate. On a positive source with detected start and end, or two undirected leaves, two incidences attain the one-root minimum among masks admitting a source path. The count-preserving selector weakly improves the universal attachment size for every instance. Other input-dependent masks and graph formats have separate optimality obligations.',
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
    return result
