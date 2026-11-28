# Technique-transfer ledger

[Machine-readable ledger](transfer_ledger.json) covers every named SAT inventory entry in both directions and separately records the mechanisms actually derived/implemented/tested. A tested row/edge predicate is not a claim that all deductions of the corresponding complete algorithm are equivalent.

## Mechanism-level evidence

| ID / mechanism | Actual status | SAT to Hamiltonian | Hamiltonian to SAT |
|---|---|---|---|
| GT01 / Unit/cardinality and degree forcing | specific_gadget_partial_states_tested | SAT row-entry predicates transported to native required edges/arcs; not an equivalence of all unit-propagation closures | Degree reasons yield Boolean cardinality consequences; native reason compiler pending |
| GT02 / Proper subtours and learned nogoods | periodic_native_checks_inside_sat_implemented_and_count_tested | General CDCL reason analysis/backjumping still pending | Certified edge module emits proper-subtour clauses during DPLL; signed renaming and host conjunction supported; arbitrary module discovery pending |
| GT03 / Rubin F7/F8 reachability and F9 articulation | reference_dfs_implemented_and_count_tested | Failed assumptions can invoke native connectivity feasibility; scheduling and cached reasons pending | Conditional reachability failures require assumption-dependent cut/nogood reasons, not unconditional deletion |
| GT04 / Separator messages and component counting | single_spanning_path_interface_counts_tested | Boundary-dependent counts generalize SAT component caches; arbitrary separator states pending | Compile feasible connectivity states and multiplicities; never replace two completions by one unweighted skeleton model |
| GT05 / Autarkies and pure assignments | count_safety_counterexamples_recorded_transfer_pending | Need boundary completion relation/count function; one reconstructed witness is insufficient | A dispensable native component can still have multiple completions |
| GT06 / Elimination and interface compilation | research_pending | Eliminate gadget interiors into exact boundary relations; table/diagram blowup must be measured | Native elimination may produce a global constraint rather than short CNF |
| GT07 / Watched supports and reversible state | engineering_transfer_pending | Watch supports in degree/port constraints; preservation and amortized costs need implementation | Trail/data-structure ideas transfer more readily than identical heuristic decisions |
| GT08 / Branching, restarts and heuristics | semantic_branches_tested_broad_performance_transfer_pending | A literal/auxiliary branch can map to a disjunction of native conditions | An undirected edge maps to a union of directed orientations, not one arbitrary arc |
| GT09 / Integer-row minimum bounds into SAT explanations | native_row_reasons_inside_sat_implemented_and_count_tested | Not a Hamiltonian transfer; new binary-ILP/SAT direction has its own explicit binding and reason certificate | ILP row assumptions compile to checked Boolean nogoods/propagations; full iff module binding, signed renaming and host conjunction supported; general cuts and discovery pending |
| GT10 / Exact degree-two path boundary messages in MaxCut | native_elimination_expansion_and_signed_wire_counts_tested | SAT OR penalties become signed cut constraints with unique hard-wire interiors; no blanket Hamiltonian transfer claimed | Boundary state and multiplicity must survive elimination; general SAT propagator pending |
| GT11 / Forced path endpoints and tight TSP cost support | cycle_engine_reused_with_exact_native_witness_reconstruction | Forced endpoints expose a mandatory return edge; cycle propagation applies | Budget equal to v times the minimum edge weight restricts TSP exactly to minimum-weight support; general weighted explanations pending |
| GT12 / Shared unique exact-one OR kernel across Hamiltonian and Boolean constraints | shared_implementation_local_fibers_and_both_domain_counts_tested | The same exact-one relations drive the port gadget and native constraint model; not a claim of identical propagation closures | Graph-gadget gate semantics exposed as exact-one clauses with unique slack reconstruction |
| GT13 / Finite-table support propagation and exact free-domain products | native_exact_one_and_NAE_engines_tested; broader CSP schema pending | No blanket graph transfer; native support engine preserves every table completion and unused-variable factor | Typed Boolean zero certificates avoid constructing large false gadget instances; pure SAT module discovery remains pending |
| GT14 / Recognized weighted Steiner incidence networks reuse native exact-cover search | graph_and_cost_predicate_checked; relabelled_and_perturbed_instances_count_tested | No blanket SAT or Hamiltonian closure claim; graph/count structure is checked directly before specialized native search | Root/element budget theorem gives unique edge witnesses; near-miss budgets and weights fall back to general Steiner search |
| GT15 / Maximum-score/count bucket elimination on compressed cut boundaries | native_threshold_guard_ties_fixed_variables_and_all_graphs_through_five_vertices_tested | Shared finite-interface principle; no full SAT/Hamiltonian propagation equivalence claimed | Scores add and multiplicities multiply; tied maxima add counts. Threshold below the maximum requires the full native fallback, because suboptimal assignments may qualify. |
| GT16 / Generalized table filtering through the hidden-variable binary encoding | all_256_ternary_boolean_tables_all_27_nonempty_domain_restrictions_and_seeded_tables_tested | Concrete CSP/binary-CSP transfer; no blanket Hamiltonian closure claim | Binary arc-support filtering preserves original-variable domains of generalized table filtering. Tuple variables have unique values per original solution; unused original variables remain. |
| GT17 / Eliminate a final determined OR gate into a native clause boundary | signed_repeated_and_empty_clauses_counted_across_SAT_QUBO_and_CSP | No Hamiltonian-port shortcut claimed; this transfer uses terminal clause boundaries in QUBO and table constraints | The final binary OR is represented by nonnegative (1-a)(1-b) or an allowed-pair table, saving one auxiliary per clause of width at least two while preserving the unique prefix extension. |
| GT18 / Matching support filtering for injective graph maps | native_kernel_and_count_contract_tested | Specific graph-map/constraint transfer; no blanket SAT/Hamiltonian closure claim. Compact assumption-dependent SAT reasons remain pending. | Forced-edge matching checks remove exactly unsupported all-different values; all 689 small domain vectors independently enumerated. Reference support implementation, not the optimized Regin SCC algorithm. |
| GT19 / Longest-path bounds on directed acyclic hosts | native_kernel_and_count_contract_tested | Specific graph-map/constraint transfer; no blanket SAT/Hamiltonian closure claim. Compact assumption-dependent SAT reasons remain pending. | Prefix/suffix path bounds prune impossible images; the unique full-length spine fixes typed CSP candidate blocks. Native map sets agree with independent enumeration. |
| GT20 / Clique counting behind full labeled graph maps | native_kernel_and_count_contract_tested | Specific graph-map/constraint transfer; no blanket SAT/Hamiltonian closure claim. Compact assumption-dependent SAT reasons remain pending. | A complete pattern reduces to exact-size clique counting times pattern-order factorial. Compact CSP candidate graphs preserve assignment counts through a proved uniform factorial fiber. |
| GT21 / Cycle maps through closed-walk and Hamiltonian kernels | native_kernel_and_count_contract_tested | Specific graph-map/constraint transfer; no blanket SAT/Hamiltonian closure claim. Compact assumption-dependent SAT reasons remain pending. | Raw homomorphisms use trace(A^n); spanning injective maps restore labeled rotations/orientations to canonical Hamiltonian cycles. Six-cycle self-counts are 132/12/12, so arbitrary homomorphism counts cannot be divided by cycle automorphisms. |
| GT22 / Functional exactly-one prefixes terminate in a three-way relation | native_kernel_and_count_contract_tested | Specific graph-map/constraint transfer; no blanket SAT/Hamiltonian closure claim. Compact assumption-dependent SAT reasons remain pending. | A three-input terminal eliminates one redundant OR output, saving one variable, two clauses and four literal occurrences versus the previous compact graph-domain counter. Unique fibers and size algebra exhausted through seven inputs; indexed exact-cover and X3C encoders now share the kernel, with updated size formulas and frequency-crossing tests. |
| GT23 / Shared conflict supports and cardinality-polynomial component counting | native_graph_packing_and_matching_kernels_exhaustively_count_tested | Specific incidence/matching transfer; arbitrary SAT discovery and compact reason extraction remain pending. | Identical row-conflict predicates support graph independent sets, indexed packing and threshold 3DM. Disconnected native components convolve cardinality polynomials, retaining every feasible size and all empty-row choices. |
| GT24 / Exact-one cycles and forced-column Algorithm X in perfect matching | 4488_signed_formulas_inverse_checked_with_268_full_target_subset_oracles | Signed exact-one literals become native triple-cycle choices and forced clause fillers; this is a matching transfer, not a blanket Hamiltonian closure theorem. | Indexed exact cover, X3C and perfect 3DM share iterative minimum-support and singleton forcing. Residual caches retain branch multiplicities; native tests recover 2^100 free choices without enumerating them. Balanced threshold matching and uniform packing at full capacity reuse the exact-cover kernel; their complete small oracles and dense counts are tested. Global SAT reason export remains pending. |
| GT25 / Disjoint obstruction branches and SCC cardinality polynomials | 83763_graph_bound_cases_and_532181_arc_subset_oracle_configurations_checked | Deletion solvers partition cycle branches by the first deleted undecided slot, retaining earlier slots. This adapts disjoint Boolean branching; it is not a claim about every Hamiltonian heuristic. | Cycle, forest and odd-cycle obstructions become deletion clauses; bounded enumeration falls back to functional reachability. SCC and component polynomials preserve all bounded deletion supersets. General assumption-dependent reason export remains pending. |
| GT26 / Checked cover patterns and multiplicity-aware native counting | graph_only_fan_port_and_bidirected_views_checked_with_slack_fibers_and_relabeling | Local truth-row cliques provide a structural cover lower bound. Tight budgets give direct exact deletion gadgets; native conflict kernels reuse bounded independent-set counts. | Optional deletion slots are weighted by remaining-budget binomial sums. Unequal fibers 1,4,4 and 1,13,13 are preserved rather than divided by an unjustified constant. Tightness alone permits projection. |
| GT27 / Functional truth-row elimination from recognized graphs into SAT | all_small_cnf_images_inverse_checked_with_ambiguous_rows_rejected | A graph clique partition plus checked pair/table adjacency certifies each row as a unique function of at most three Boolean choices. This is functional variable elimination, with no novelty claim. | Delete determined row variables and emit forbidden-pattern clauses. All four deletion domains recover a three-variable single clause and 100 free variables with exact counts. Failed structural checks retain the full encoding; global technique closure remains pending. |
| GT28 / Clique-block cardinality polynomials and free matching choices | 8705_graph_bound_cases_and_all_1100_full_polynomials_checked | Canonical least-vertex clique blocks give disjoint count branches; original graph components multiply block polynomials. Independent Boolean choices become split/merged disjoint edges with exact count 2^n. | Complementation preserves the full restricted-growth vector in normalized coloring. Raw labeled-color and overlapping edge-cover counts remain separate. |
| GT29 / Functional binary value-precedence prefix maxima | four_bit_arithmetic_truth_tables_and_3078_small_outgoing_recipe_audits | Canonical first-occurrence labels use a shared binary prefix maximum. Each new label is at most maximum+1, with full comparison and mux definitions and triangular bit domains. | This compiles a coloring/partition symmetry discipline into compact exact SAT. Dense 64-vertex tests compare literal costs and evaluate inverse maps; propagation strength and novel performance claims remain unproved. |
| GT30 / Simplicial elimination with falling-factorial count coefficients | small_graph_oracles_and_large_2^100_count_without_enumeration_checked | A simplicial conflict vertex contributes chromatic factor q-d; coefficient j becomes old[j-1]+(j-d)*old[j]. Truncation retains every count through the requested block bound. | The native partition kernel is used by normalized graph coloring, preserving all color-orbit witnesses without dividing by a guessed factorial. Nonchordal inputs keep the complete fallback. |
| GT31 / Unique variable-length walk padding and Hamiltonian endpoint kernels | 17410_graph_bound_kind_cases_2200_spanning_bridges_and_4104_outgoing_audits | Simple paths/cycles use canonical orientation and one sentinel suffix in SAT. Prefix lengths and helpers are functions of the source witness, with no padding multiplicity. | Spanning bounds reuse mature native Hamiltonian kernels. General endpoint/visited-set DP adds path-order multiplicities, while tree, complete and degree-two component formulas count structured cases directly. Edgeless paths use a minimum-width binary vertex index. |

See [Rubin audit](RUBIN_AUDIT.md), [gadget tracing](TECHNIQUE_TRANSFER.md) and [composition policy](COMPOSITION.md). Evidence paths are included in the JSON records.

## Ranks 11-12 native transport

Set cover and hitting set transpose to identical obligation bitsets on the same membership vector. The native minimum-support engine therefore preserves its complete search trace, not just the final count. All 4,335 indexed-system/bound fixtures check both arrays and model order. The incidence witness bijections are also Lean-proved. General SAT discovery/support explanations remain separate work. [Evidence](SET_COVER.md).

## Ranks 13-25 transfer evidence

The new [K25 constructions](K25.md) implement degree-two cut messages, forced-endpoint path kernels and tight-budget TSP support. Arithmetic, coloring, Steiner and domination have explicit native bounds and tested witness bridges; broader explanation and heuristic transport remains pending. The JSON lists each domain expansion separately.

## All 91 named SAT techniques

Each directional cell is explicitly pending its own proof, native operation and validation; related mechanism examples above are not blanket completion certificates.

| Technique | SAT to Hamiltonian | Hamiltonian to SAT |
|---|---|---|
| `sat-tech:001` Duplicate-literal removal | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:002` Duplicate-clause removal | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:003` Tautology deletion | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:004` Forward subsumption | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:005` Backward subsumption | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:006` Self-subsuming resolution | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:007` Unit propagation | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:008` Failed-literal probing | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:009` Necessary assignments from both branches | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:010` Double look-ahead | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:011` Local learning during look-ahead | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:012` Constraint resolvents | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:013` Binary resolution closure | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:014` Hyper-binary resolution | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:015` Asymmetric literal elimination | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:016` Clause vivification | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:017` Strongly-connected-component equivalences | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:018` SCC contradiction detection | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:019` Binary failed-literal reachability | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:020` Transitive reduction of binary implications | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:021` Stamping-based implication reasoning | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:022` Separate binary implication arrays | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:023` Bounded variable elimination | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:024` Gate-aware variable elimination | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:025` Semantic elimination with BDDs or truth tables | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:026` Bounded variable addition | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:027` Full-definition variable addition | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:028` Blocked clause elimination | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:029` Asymmetric blocked clause elimination | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:030` Covered clause elimination | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:031` Reverse-unit-propagation clause addition | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:032` RAT/blocked clause addition | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:033` Pure-literal autarkies | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:034` Autarky detection by look-ahead | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:035` Look-ahead autarky resolvents | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:036` General autarky reduction | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:037` Lean-kernel computation | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:038` SAT-based autarky search | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:039` Matching autarkies | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:040` Linear autarkies | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:041` Balanced autarkies | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:042` Generalized unit propagation with autarkies | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:043` Connected-component decomposition | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:044` XOR extraction | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:045` Gaussian elimination on parity constraints | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:046` Circuit gate recognition | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:047` Structural hashing | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:048` BDD sweeping | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:049` SAT sweeping | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:050` Stalmarck-style reasoning | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:051` Recursive learning | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:052` Cone-of-influence reduction | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:053` Renamable-Horn detection and subsolving | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:054` Implication graph and reason trail | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:055` First-UIP conflict analysis | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:056` Nonchronological backjumping | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:057` Recursive learned-clause minimization | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:058` Conflict-driven activity branching | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:059` Phase saving | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:060` Deterministic restart schedules | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:061` Learned-clause database reduction | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:062` Two-watched literals | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:063` Blocking-literal watch optimization | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:064` Inprocessing at deterministic checkpoints | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:065` Incremental solving under assumptions | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:066` Unsatisfiable core extraction | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:067` Clause-reduction branching score | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:068` Weighted-binary branching score | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:069` Backbone-search branching score | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:070` Product and complementary branch measures | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:071` Deterministic candidate preselection | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:072` Tree-based look-ahead | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:073` Eager ternary implication tables | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:074` Chronological DPLL with disjoint branching | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:075` Free-variable accounting | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:076` Component caching | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:077` Deterministic decomposition and counting DPLL | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:078` Knowledge compilation to d-DNNF | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:079` BDD exact counting | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:080` Exact model enumeration with blocking clauses | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:081` Counting-safe preprocessing reconstruction | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:082` Full Tseitin equivalences | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:083` Polarity-aware Plaisted-Greenbaum encoding | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:084` Pairwise cardinality encoding | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:085` Sequential counters and totalizers | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:086` Sorting/cardinality networks | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:087` Binary adder PB encodings | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:088` Symmetry breaking | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:089` Resolution proof checking | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:090` RUP/DRAT/LRAT-style proof logging | Pending technique-specific audit | Pending technique-specific audit |
| `sat-tech:091` Native propagator explanations / lazy clauses | Pending technique-specific audit | Pending technique-specific audit |
