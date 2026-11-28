"""Track the full SAT inventory without declaring unproved native transfers."""

import hashlib
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]


def main():
    source=ROOT/"sat_techniques.json"
    techniques=json.loads(source.read_text(encoding="utf-8"))["techniques"]
    mechanisms=[
        {"id":"GT01","mechanism":"Unit/cardinality and degree forcing","status":"specific_gadget_partial_states_tested",
         "sat_to_hamiltonian":"SAT row-entry predicates transported to native required edges/arcs; not an equivalence of all unit-propagation closures",
         "hamiltonian_to_sat":"Degree reasons yield Boolean cardinality consequences; native reason compiler pending",
         "evidence":"tests/test_graph_transfer.py; tests/test_k4_transfer.py"},
        {"id":"GT02","mechanism":"Proper subtours and learned nogoods","status":"periodic_native_checks_inside_sat_implemented_and_count_tested",
         "sat_to_hamiltonian":"General CDCL reason analysis/backjumping still pending",
         "hamiltonian_to_sat":"Certified edge module emits proper-subtour clauses during DPLL; signed renaming and host conjunction supported; arbitrary module discovery pending",
         "evidence":"structural.py; tests/test_structural.py; results/structural_benchmark.json; STRUCTURAL_SAT.md"},
        {"id":"GT03","mechanism":"Rubin F7/F8 reachability and F9 articulation","status":"reference_dfs_implemented_and_count_tested",
         "sat_to_hamiltonian":"Failed assumptions can invoke native connectivity feasibility; scheduling and cached reasons pending",
         "hamiltonian_to_sat":"Conditional reachability failures require assumption-dependent cut/nogood reasons, not unconditional deletion",
         "evidence":"tests/test_rubin.py; RUBIN_AUDIT.md"},
        {"id":"GT04","mechanism":"Separator messages and component counting","status":"single_spanning_path_interface_counts_tested",
         "sat_to_hamiltonian":"Boundary-dependent counts generalize SAT component caches; arbitrary separator states pending",
         "hamiltonian_to_sat":"Compile feasible connectivity states and multiplicities; never replace two completions by one unweighted skeleton model",
         "evidence":"rubin.py spanning_path_messages; tests/test_rubin.py"},
        {"id":"GT05","mechanism":"Autarkies and pure assignments","status":"count_safety_counterexamples_recorded_transfer_pending",
         "sat_to_hamiltonian":"Need boundary completion relation/count function; one reconstructed witness is insufficient",
         "hamiltonian_to_sat":"A dispensable native component can still have multiple completions",
         "evidence":"tests/test_boundaries.py; COUNTING.md"},
        {"id":"GT06","mechanism":"Elimination and interface compilation","status":"research_pending",
         "sat_to_hamiltonian":"Eliminate gadget interiors into exact boundary relations; table/diagram blowup must be measured",
         "hamiltonian_to_sat":"Native elimination may produce a global constraint rather than short CNF",
         "evidence":"TECHNIQUE_TRANSFER.md"},
        {"id":"GT07","mechanism":"Watched supports and reversible state","status":"engineering_transfer_pending",
         "sat_to_hamiltonian":"Watch supports in degree/port constraints; preservation and amortized costs need implementation",
         "hamiltonian_to_sat":"Trail/data-structure ideas transfer more readily than identical heuristic decisions",
         "evidence":"SOLVERS.md; SAT_TECHNIQUES.md"},
        {"id":"GT08","mechanism":"Branching, restarts and heuristics","status":"semantic_branches_tested_broad_performance_transfer_pending",
         "sat_to_hamiltonian":"A literal/auxiliary branch can map to a disjunction of native conditions",
         "hamiltonian_to_sat":"An undirected edge maps to a union of directed orientations, not one arbitrary arc",
         "evidence":"tests/test_transfer.py; tests/test_k4_transfer.py"},
    ]
    mechanisms.append({"id":"GT09","mechanism":"Integer-row minimum bounds into SAT explanations",
                       "status":"native_row_reasons_inside_sat_implemented_and_count_tested",
                       "sat_to_hamiltonian":"Not a Hamiltonian transfer; new binary-ILP/SAT direction has its own explicit binding and reason certificate",
                       "hamiltonian_to_sat":"ILP row assumptions compile to checked Boolean nogoods/propagations; full iff module binding, signed renaming and host conjunction supported; general cuts and discovery pending",
                       "evidence":"linear_transfer.py; tests/test_linear_transfer.py; CLASSIC.md; TRANSFER_PRIORITIES.md"})
    mechanisms += [
        dict(id='GT10',mechanism='Exact degree-two path boundary messages in MaxCut',status='native_elimination_expansion_and_signed_wire_counts_tested',sat_to_hamiltonian='SAT OR penalties become signed cut constraints with unique hard-wire interiors; no blanket Hamiltonian transfer claimed',hamiltonian_to_sat='Boundary state and multiplicity must survive elimination; general SAT propagator pending',evidence='cut_transfer.py; reductions25.py; tests/test_k25.py; K25.md'),
        dict(id='GT11',mechanism='Forced path endpoints and tight TSP cost support',status='cycle_engine_reused_with_exact_native_witness_reconstruction',sat_to_hamiltonian='Forced endpoints expose a mandatory return edge; cycle propagation applies',hamiltonian_to_sat='Budget equal to v times the minimum edge weight restricts TSP exactly to minimum-weight support; general weighted explanations pending',evidence='rubin.py; tsp.py; tests/test_k25.py; tests/test_rubin.py; tests/test_tsp_cnf.py; K25.md')]
    mechanisms += [
        dict(id='GT12',mechanism='Shared unique exact-one OR kernel across Hamiltonian and Boolean constraints',status='shared_implementation_local_fibers_and_both_domain_counts_tested',sat_to_hamiltonian='The same exact-one relations drive the port gadget and native constraint model; not a claim of identical propagation closures',hamiltonian_to_sat='Graph-gadget gate semantics exposed as exact-one clauses with unique slack reconstruction',evidence='families/boolean_gadgets.py; hamiltonian.py; transforms/boolean.py; tests/test_boolean_family.py'),
        dict(id='GT13',mechanism='Finite-table support propagation and exact free-domain products',status='native_exact_one_and_NAE_engines_tested; broader CSP schema pending',sat_to_hamiltonian='No blanket graph transfer; native support engine preserves every table completion and unused-variable factor',hamiltonian_to_sat='Typed Boolean zero certificates avoid constructing large false gadget instances; pure SAT module discovery remains pending',evidence='families/table_engine.py; families/boolean.py; BOOLEAN_FAMILY.md')]
    mechanisms.append(dict(id='GT14',mechanism='Recognized weighted Steiner incidence networks reuse native exact-cover search',status='graph_and_cost_predicate_checked; relabelled_and_perturbed_instances_count_tested',sat_to_hamiltonian='No blanket SAT or Hamiltonian closure claim; graph/count structure is checked directly before specialized native search',hamiltonian_to_sat='Root/element budget theorem gives unique edge witnesses; near-miss budgets and weights fall back to general Steiner search',evidence='families/steiner.py; tests/test_steiner_transfer.py; BOOLEAN_FAMILY.md'))
    mechanisms.append(dict(id='GT15',mechanism='Maximum-score/count bucket elimination on compressed cut boundaries',status='native_threshold_guard_ties_fixed_variables_and_all_graphs_through_five_vertices_tested',sat_to_hamiltonian='Shared finite-interface principle; no full SAT/Hamiltonian propagation equivalence claimed',hamiltonian_to_sat='Scores add and multiplicities multiply; tied maxima add counts. Threshold below the maximum requires the full native fallback, because suboptimal assignments may qualify.',evidence='families/factor_engine.py; families/cut_elimination.py; tests/test_cut_elimination.py; NATIVE_SEARCH.md; PAPERS.md P81'))
    mechanisms.append(dict(id='GT16',mechanism='Generalized table filtering through the hidden-variable binary encoding',status='all_256_ternary_boolean_tables_all_27_nonempty_domain_restrictions_and_seeded_tables_tested',sat_to_hamiltonian='Concrete CSP/binary-CSP transfer; no blanket Hamiltonian closure claim',hamiltonian_to_sat='Binary arc-support filtering preserves original-variable domains of generalized table filtering. Tuple variables have unique values per original solution; unused original variables remain.',evidence='families/csp.py; families/table_engine.py; transforms/constraints.py; tests/test_constraint_family.py; PAPERS.md P82'))
    mechanisms.append(dict(id='GT17',mechanism='Eliminate a final determined OR gate into a native clause boundary',status='signed_repeated_and_empty_clauses_counted_across_SAT_QUBO_and_CSP',sat_to_hamiltonian='No Hamiltonian-port shortcut claimed; this transfer uses terminal clause boundaries in QUBO and table constraints',hamiltonian_to_sat='The final binary OR is represented by nonnegative (1-a)(1-b) or an allowed-pair table, saving one auxiliary per clause of width at least two while preserving the unique prefix extension.',evidence='transforms/constraints.py; encodings/constraint_sizes.py; tests/test_constraint_family.py; CONSTRAINT_FAMILY.md'))
    for identifier, mechanism, result, evidence in [
        ('GT18','Matching support filtering for injective graph maps',
         'Forced-edge matching checks remove exactly unsupported all-different values; all 689 small domain vectors independently enumerated. Reference support implementation, not the optimized Regin SCC algorithm.',
         'families/all_different.py; tests/test_graph_map_family.py; GRAPH_MAPS.md'),
        ('GT19','Longest-path bounds on directed acyclic hosts',
         'Prefix/suffix path bounds prune impossible images; the unique full-length spine fixes typed CSP candidate blocks. Native map sets agree with independent enumeration.',
         'families/graph_maps.py; transforms/graph_maps.py; tests/test_graph_map_family.py; GRAPH_MAPS.md'),
        ('GT20','Clique counting behind full labeled graph maps',
         'A complete pattern reduces to exact-size clique counting times pattern-order factorial. Compact CSP candidate graphs preserve assignment counts through a proved uniform factorial fiber.',
         'families/clique_counts.py; transforms/graph_maps.py; tests/test_graph_map_transfers.py; GRAPH_MAPS.md'),
        ('GT21','Cycle maps through closed-walk and Hamiltonian kernels',
         'Raw homomorphisms use trace(A^n); spanning injective maps restore labeled rotations/orientations to canonical Hamiltonian cycles. Six-cycle self-counts are 132/12/12, so arbitrary homomorphism counts cannot be divided by cycle automorphisms.',
         'families/cycle_maps.py; tests/test_graph_map_transfers.py; GRAPH_MAPS.md'),
        ('GT22','Functional exactly-one prefixes terminate in a three-way relation',
         'A three-input terminal eliminates one redundant OR output, saving one variable, two clauses and four literal occurrences versus the previous compact graph-domain counter. Unique fibers and size algebra exhausted through seven inputs; indexed exact-cover and X3C encoders now share the kernel, with updated size formulas and frequency-crossing tests.',
         'encodings/exact_one.py; tests/test_graph_map_encodings.py; GRAPH_MAPS.md'),
    ]:
        mechanisms.append(dict(id=identifier,mechanism=mechanism,
            status='native_kernel_and_count_contract_tested',
            sat_to_hamiltonian='Specific graph-map/constraint transfer; no blanket SAT/Hamiltonian closure claim. Compact assumption-dependent SAT reasons remain pending.',
            hamiltonian_to_sat=result,evidence=evidence))
    mechanisms += [
        dict(id='GT23',mechanism='Shared conflict supports and cardinality-polynomial component counting',
             status='native_graph_packing_and_matching_kernels_exhaustively_count_tested',
             sat_to_hamiltonian='Specific incidence/matching transfer; arbitrary SAT discovery and compact reason extraction remain pending.',
             hamiltonian_to_sat='Identical row-conflict predicates support graph independent sets, indexed packing and threshold 3DM. Disconnected native components convolve cardinality polynomials, retaining every feasible size and all empty-row choices.',
             evidence='families/independent_sets.py; families/set_matching.py; tests/test_set_matching.py; SET_MATCHING.md'),
        dict(id='GT24',mechanism='Exact-one cycles and forced-column Algorithm X in perfect matching',
             status='4488_signed_formulas_inverse_checked_with_268_full_target_subset_oracles',
             sat_to_hamiltonian='Signed exact-one literals become native triple-cycle choices and forced clause fillers; this is a matching transfer, not a blanket Hamiltonian closure theorem.',
             hamiltonian_to_sat='Indexed exact cover, X3C and perfect 3DM share iterative minimum-support and singleton forcing. Residual caches retain branch multiplicities; native tests recover 2^100 free choices without enumerating them. Balanced threshold matching and uniform packing at full capacity reuse the exact-cover kernel; their complete small oracles and dense counts are tested. Global SAT reason export remains pending.',
             evidence='families/exact_cover.py; transforms/set_matching.py; tests/test_set_matching.py; SET_MATCHING.md')]
    mechanisms += [
        dict(id='GT25',mechanism='Disjoint obstruction branches and SCC cardinality polynomials',
             status='83763_graph_bound_cases_and_532181_arc_subset_oracle_configurations_checked',
             sat_to_hamiltonian='Deletion solvers partition cycle branches by the first deleted undecided slot, retaining earlier slots. This adapts disjoint Boolean branching; it is not a claim about every Hamiltonian heuristic.',
             hamiltonian_to_sat='Cycle, forest and odd-cycle obstructions become deletion clauses; bounded enumeration falls back to functional reachability. SCC and component polynomials preserve all bounded deletion supersets. General assumption-dependent reason export remains pending.',
             evidence='families/obstructions.py; families/deletion_search.py; encodings/deletion_cnf.py; tests/test_deletion_native.py; GRAPH_DELETION.md'),
        dict(id='GT26',mechanism='Checked cover patterns and multiplicity-aware native counting',
             status='graph_only_fan_port_and_bidirected_views_checked_with_slack_fibers_and_relabeling',
             sat_to_hamiltonian='Local truth-row cliques provide a structural cover lower bound. Tight budgets give direct exact deletion gadgets; native conflict kernels reuse bounded independent-set counts.',
             hamiltonian_to_sat='Optional deletion slots are weighted by remaining-budget binomial sums. Unequal fibers 1,4,4 and 1,13,13 are preserved rather than divided by an unjustified constant. Tightness alone permits projection.',
             evidence='families/deletion_views.py; families/independent_sets.py; transforms/deletions.py; tests/test_deletion_encodings.py; GRAPH_DELETION.md'),
        dict(id='GT27',mechanism='Functional truth-row elimination from recognized graphs into SAT',
             status='all_small_cnf_images_inverse_checked_with_ambiguous_rows_rejected',
             sat_to_hamiltonian='A graph clique partition plus checked pair/table adjacency certifies each row as a unique function of at most three Boolean choices. This is functional variable elimination, with no novelty claim.',
             hamiltonian_to_sat='Delete determined row variables and emit forbidden-pattern clauses. All four deletion domains recover a three-variable single clause and 100 free variables with exact counts. Failed structural checks retain the full encoding; global technique closure remains pending.',
             evidence='families/cover_tables.py; encodings/deletion_cnf.py; tests/test_deletion_encodings.py; GRAPH_DELETION.md')]
    mechanisms += [
        dict(id='GT28',mechanism='Clique-block cardinality polynomials and free matching choices',status='8705_graph_bound_cases_and_all_1100_full_polynomials_checked',sat_to_hamiltonian='Canonical least-vertex clique blocks give disjoint count branches; original graph components multiply block polynomials. Independent Boolean choices become split/merged disjoint edges with exact count 2^n.',hamiltonian_to_sat='Complementation preserves the full restricted-growth vector in normalized coloring. Raw labeled-color and overlapping edge-cover counts remain separate.',evidence='families/partitions.py; transforms/partitions.py; tests/test_partitions.py; CLIQUE_PARTITIONS.md'),
        dict(id='GT29',mechanism='Functional binary value-precedence prefix maxima',status='four_bit_arithmetic_truth_tables_and_3078_small_outgoing_recipe_audits',sat_to_hamiltonian='Canonical first-occurrence labels use a shared binary prefix maximum. Each new label is at most maximum+1, with full comparison and mux definitions and triangular bit domains.',hamiltonian_to_sat='This compiles a coloring/partition symmetry discipline into compact exact SAT. Dense 64-vertex tests compare literal costs and evaluate inverse maps; propagation strength and novel performance claims remain unproved.',evidence='encodings/value_precedence.py; encodings/partition_cnf.py; tests/test_partitions.py; CLIQUE_PARTITIONS.md'),
        dict(id='GT30',mechanism='Simplicial elimination with falling-factorial count coefficients',status='small_graph_oracles_and_large_2^100_count_without_enumeration_checked',sat_to_hamiltonian='A simplicial conflict vertex contributes chromatic factor q-d; coefficient j becomes old[j-1]+(j-d)*old[j]. Truncation retains every count through the requested block bound.',hamiltonian_to_sat='The native partition kernel is used by normalized graph coloring, preserving all color-orbit witnesses without dividing by a guessed factorial. Nonchordal inputs keep the complete fallback.',evidence='families/partitions.py; families/coloring.py; tests/test_partitions.py; tests/test_coloring_count.py; CLIQUE_PARTITIONS.md'),
        dict(id='GT31',mechanism='Unique variable-length walk padding and Hamiltonian endpoint kernels',status='17410_graph_bound_kind_cases_2200_spanning_bridges_and_4104_outgoing_audits',sat_to_hamiltonian='Simple paths/cycles use canonical orientation and one sentinel suffix in SAT. Prefix lengths and helpers are functions of the source witness, with no padding multiplicity.',hamiltonian_to_sat='Spanning bounds reuse mature native Hamiltonian kernels. General endpoint/visited-set DP adds path-order multiplicities, while tree, complete and degree-two component formulas count structured cases directly. Edgeless paths use a minimum-width binary vertex index.',evidence='families/walks.py; transforms/walks.py; encodings/walk_cnf.py; tests/test_walks.py; LONG_WALKS.md')]
    rows=[{"id":r["id"],"name":r["name"],"family":r["family"],"source_locator":r["source_locator"],
           "counting_effect":r["counting_effect"],"sat_to_hamiltonian":"technique_specific_audit_pending",
           "hamiltonian_to_sat":"technique_specific_audit_pending"} for r in techniques]
    data={"schema_version":1,"sat_inventory_sha256":hashlib.sha256(source.read_bytes()).hexdigest(),
          "principle":"A full-witness bijection transports predicates; compact native propagation and competitive performance are separate obligations.",
          "mechanisms":mechanisms,"sat_inventory_directional_audits":rows,
          "status_note":"Mechanism examples do not certify all 91 named handbook techniques or both complete solver closures."}
    data['domain_expansions']=[{
        'ranks':[11,12], 'domains':['set-cover','hitting-set'],
        'mechanism':'incidence-transpose transport of minimum-support search and residual counts',
        'status':'native_constraint_bitsets_and_complete_search_traces_equal_on_all_4335_fixtures',
        'formal_scope':'formal/NPFormal/SetDuality.lean proves both witness bijections; executable trace bridge tested separately',
        'sat_bridge':'Both domains emit ILP rows directly; existing row-reason SAT module can consume the functional ILP encoding. General discovery/global support learning remains pending.',
        'evidence':'set_cover.py; tests/test_set_cover.py; SET_COVER.md'}]
    data['domain_expansions'] += [
        dict(ranks=[13,14],domains=['graph-coloring','3-coloring'],mechanism='palette-normalized unique OR boundary graph and binary functional verifier',status='gadget_boundary_fibers_exhaustively_tested; DSATUR-to-SAT reason extraction pending',evidence='K25.md; tests/test_k25.py'),
        dict(ranks=[15,16,17,19,20],domains=['subset-sum','knapsack','partition','maxsat','weighted-partial-maxsat'],mechanism='binary arithmetic bounds, signed ILP rows and functional clause truth values',status='native_bounds_and_count_bijections_tested; existing ILP explanation bridge reusable; general donor-technique audit pending',evidence='K25.md; tests/test_k25.py; linear_transfer.py'),
        dict(ranks=[18,21,22,23],domains=['max-cut','directed-hamiltonian-path','undirected-hamiltonian-path','st-directed-hamiltonian-path'],mechanism='degree-two messages and forced-endpoint cycle kernels',status='native_transfers_implemented_and_count_tested',evidence='cut_transfer.py; rubin.py; K25.md; tests/test_k25.py'),
        dict(ranks=[24,25],domains=['steiner-tree','dominating-set'],mechanism='acyclic/reachability bounds and closed-neighborhood support obligations',status='native_bounds_and_verifier_relations_tested; compact SAT reasons and general heuristic transfer pending',evidence='domains25.py; verifier25.py; tests/test_k25.py; K25.md')]
    data['domain_expansions'].append(dict(ranks=[30,31,32,33,34],domains=['positive-1-in-3sat','1-in-3sat','nae-3sat','positive-nae-3sat','circuit-sat'],mechanism='shared unique OR interfaces, native table support propagation and reachable circuit compilation',status='native_solvers_gadget_truth_tables_and_counted_compositions_tested',evidence='BOOLEAN_FAMILY.md; tests/test_boolean_family.py; results/family_boolean.json'))
    data['domain_expansions'].append(dict(ranks=[35,36,37,38],domains=['pseudo-boolean-sat','qubo-threshold','finite-csp','binary-csp'],mechanism='shared signed-row propagation, product linearization, terminal OR elimination and hidden-variable support filtering',status='native_models_count_bijections_exact_maps_and_filtering_transfer_tested',evidence='CONSTRAINT_FAMILY.md; tests/test_constraint_family.py; results/family_constraints.json'))
    data['domain_expansions'].append(dict(ranks=[39,40,41,42,43],
        domains=['list-3-coloring','precoloring-extension-3','graph-homomorphism','subgraph-isomorphism','induced-subgraph-isomorphism'],
        mechanism='palette restrictions, matching supports, DAG bounds, clique/count fibers, cycle trace and Hamiltonian reuse, and direct functional one-hot/binary encodings',
        status='raw_direction_tagged_relations_and_native_counts_tested; undirected_only_exact_incoming_is_separate_pending_restriction',
        evidence='GRAPH_MAPS.md; tests/test_graph_map_family.py; tests/test_graph_map_encodings.py; tests/test_graph_map_transfers.py; results/family_graph_maps.json'))
    data['domain_expansions'].append(dict(ranks=[26,27,28,29],
        domains=['set-packing','x3c','3-dimensional-matching','perfect-3-dimensional-matching'],
        mechanism='incidence/intersection bijections, signed exact-one cycles with unique fillers, shared conflict polynomials and native Algorithm X',
        status='native_counts_complete_size_vectors_inverse_maps_and_boundary_cases_tested',
        evidence='SET_MATCHING.md; tests/test_set_matching.py; results/family_sets_matching.json'))
    data['domain_expansions'].append(dict(ranks=[44,45,46,47],
        domains=['feedback-vertex-set','directed-feedback-vertex-set','directed-feedback-arc-set','odd-cycle-transversal'],
        mechanism='disjoint cycle branching, SCC/component count polynomials, checked cover patterns, weighted optional slots and functional table elimination',
        status='raw_bounded_subsets_exact_incoming_outgoing_maps_and_native_counts_tested; general_dynamic_SAT_reason_export_pending',
        evidence='GRAPH_DELETION.md; tests/test_deletion_native.py; tests/test_deletion_encodings.py; results/family_deletions.json'))
    data['domain_expansions'] += [
        dict(ranks=[49],domains=['vertex-clique-partition'],mechanism='complement bijections, direct palette/matching bridges, binary value precedence, block polynomials and chordal coefficient transport',status='canonical_unordered_blocks_exact_maps_native_counts_and_size_frontiers_tested',evidence='CLIQUE_PARTITIONS.md; tests/test_partitions.py; results/family_partitions.json'),
        dict(ranks=[51,52],domains=['longest-path','longest-cycle'],mechanism='spanning inclusions, unique sentinel suffixes, native Hamiltonian reuse and endpoint-set counting',status='all_qualifying_nonempty_canonical_walks_counted_with_explicit_empty_HP_bridge',evidence='LONG_WALKS.md; tests/test_walks.py; results/family_walks.json')]
    (ROOT/"transfer_ledger.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    lines=["# Technique-transfer ledger","",
           "[Machine-readable ledger](transfer_ledger.json) covers every named SAT inventory entry in both directions and separately records the mechanisms actually derived/implemented/tested. A tested row/edge predicate is not a claim that all deductions of the corresponding complete algorithm are equivalent.","",
           "## Mechanism-level evidence","","| ID / mechanism | Actual status | SAT to Hamiltonian | Hamiltonian to SAT |","|---|---|---|---|"]
    for r in mechanisms:
        lines.append(f"| {r['id']} / {r['mechanism']} | {r['status']} | {r['sat_to_hamiltonian']} | {r['hamiltonian_to_sat']} |")
    lines += ["","See [Rubin audit](RUBIN_AUDIT.md), [gadget tracing](TECHNIQUE_TRANSFER.md) and [composition policy](COMPOSITION.md). Evidence paths are included in the JSON records.","",
              "## Ranks 11-12 native transport", "",
              "Set cover and hitting set transpose to identical obligation bitsets on the same membership vector. The native minimum-support engine therefore preserves its complete search trace, not just the final count. All 4,335 indexed-system/bound fixtures check both arrays and model order. The incidence witness bijections are also Lean-proved. General SAT discovery/support explanations remain separate work. [Evidence](SET_COVER.md).", "",
              "## Ranks 13-25 transfer evidence", "", "The new [K25 constructions](K25.md) implement degree-two cut messages, forced-endpoint path kernels and tight-budget TSP support. Arithmetic, coloring, Steiner and domination have explicit native bounds and tested witness bridges; broader explanation and heuristic transport remains pending. The JSON lists each domain expansion separately.", "",
              "## All 91 named SAT techniques","","Each directional cell is explicitly pending its own proof, native operation and validation; related mechanism examples above are not blanket completion certificates.","",
              "| Technique | SAT to Hamiltonian | Hamiltonian to SAT |","|---|---|---|"]
    for r in rows:lines.append(f"| `{r['id']}` {r['name']} | Pending technique-specific audit | Pending technique-specific audit |")
    (ROOT/"TRANSFER_LEDGER.md").write_text("\n".join(lines)+"\n",encoding="utf-8")
    print(f"Wrote {len(rows)} techniques / {2*len(rows)} directional audit cells and {len(mechanisms)} mechanism records")


if __name__=="__main__":main()
