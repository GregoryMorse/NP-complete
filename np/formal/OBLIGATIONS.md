# Numeric bridge integration (2026-11-14)

Closed mathematical layer: LinearPairs and NumericILP prove all three existing
subset-sum/knapsack/ILP adapters, ordinary inverses, exact counts, complete
signed fields/nonzeros/dense payload and polynomial bit bounds from declared
unsigned fields. ProjectedILP proves the actual signed-matrix two-port XOR row
minimum for all private dimensions, positive-uniform inheritance, strict
private-coordinate minimum and attained exact/tagged ordinary maps/counts.
Independent complete-world fixtures execute the actual codecs. Current
canonical admission is determined by the verification receipt and source hashes.

Still open: general numeric-instance row/field/payload Pareto optima, remaining
numeric primitives, native solver
refinement, machine runtime and whole k=50 closure. Forward Partition's
semantic/count/vector integration is closed in the later wave below; its
broader optimality obligations remain open. The XOR projection
bound does not exclude smaller nonprojective encodings. No novelty is asserted.
See [numeric scope and evidence](../NUMERIC_ILP.md).

## Lean obligations and exact scope

Snapshot: 2026-11-14. [Reproducible build and audit](verification.json), [module guide](README.md). Run `python np/formal/verify.py` from the repository root. The verifier uses the pinned toolchain, a 2,000,000,000-byte process-tree cap, serial dependency builds and kernel proof checking.

| Obligation | Status and checked declaration |
|---|---|
| Seeded weighted words and normalized rows | Closed: `SeededWords.modular`, `no_overflow`, `parameters` and `reference_savings`; `SeededRows` supplies actual exact/factor-two witness/count maps, integer interpretation with capacity, exact row sizes and reference savings. Python clause/model/inverse comparisons cover the new helper. The registered modular/default ILP promotion, its actual low-width admission and grouped size adapters are closed by ModularILP and ModularILPCosts. Broader contextual and Pareto optimality remains open. [Scope](../SEEDED_ARITHMETIC.md). |
| Projected cell maximum-width coordinate | Closed: `CellWidths.minimum_width` and `counted_minimum_width` require width at least three for every helper count under the prescribed coordinate decoder; actual exact/factor-two cells attain three. `CellWidthCodecs` connects the existing half/full catalogue contracts for all helper counts and positive requirements. Alternate codecs and other size coordinates remain separate. |
| Ordinary individual-fiber transport | Closed: `CountedFibers.count_of_equiv`, `counted_unique`, `paddedWitnesses`/`padded_count` and `reindexedWitnesses`/`reindexed_count` prove actual per-boundary counts and both inverses, including empty fibers and duplicate retained ports. |
| Signed-row normalization and complete clause recognition | Closed: `RowNormalization` proves both signed-sum normalizations and invariance under Boolean complementation. `WeightedClause.complete_criterion`, `RowClauseBridge.arbitrary_clause_necessary` and `arbitrary_clause_occurrence_minimum` cover arbitrary signed/repeated competing clauses on the same ordinary coordinates. Other target encodings remain outside this single-clause class. |
| Clausal ILP raw/prefix frontend | Closed for `ClausalFrontend.Supported`: any individually impossible row, or every row clausal/vacuous. Checked admission, false compaction, ordinary witness/count maps and raw/prefix parameters are proved; declared free bits remain counted. Genuine mixed arithmetic profiles are explicitly unsupported. [Scope and implementation checks](../ILP_CNF.md). |
| Clausal-versus-arithmetic row costs | Closed with h>=1, h<=q and W>=1: `WeightedRowCosts.direct_dominance` compares the three additive coordinates; `retained_support` proves h<=nnz from actual row support; `aggregate_dominance` reuses the existing layout theorem. Actual full-constructor N/M/L/ID dominance is now closed in `ILPSizeBounds`; runtime remains open. |
| Flattened fresh-ID SAT to 3-CNF | Closed: `FlatCompiler.reduction` constructs the destination instance and a bijection of valid finite witnesses. `encoding_valid`, `decoding_valid`, `decode_encode`, `encode_decode` prove both directions. The target does not retain source layout metadata. |
| Exact source-to-target parameters | Closed: `FlatCompiler.output_parameters` proves N=n+S, M=m+3S, L'=L+6S, width at most three and every emitted variable ID in range, where S=sum(max(clause length-3,0)). Signs, repetitions, empty clauses, zero clauses and unused declared variables are included. |
| Finite #SAT equality | Closed: `FiniteModels.compiled_count` instantiates the general count theorem with complete duplicate-free Boolean assignment enumerations. This is a general proof for every typed formula, beyond the finite implementation tests. |
| SAT to graph subsets and indexed packing | `SatIndependentSet.reduction`, `count_eq`, `expected_closed` and `emitted` prove S01. `SetPackingBridge.toPacking`, `toIndependent` and their size theorems prove SM01 and SM02. The incidence compiler attains `u=m` and `I=2m` for fixed rows with exact pair conflicts and at most two users per element, including all triangle-free source graphs. Canonical route admission is tracked in the source-hashed report. [Scope](../SET_MATCHING.md). |
| Declared-domain codec | Closed: `EncodingBounds.decode_encode`, `encode_injective`, `witness_length`, `compiled_polynomial_size`. A unary declared-n header retains unused variables and bounds witness length. Output encoded size is at most 32(input encoded size+1)^2. This is a size bound; machine time is separate. |
| Cover certificate checker | Closed: `CoverChecker.check_sound` and `check_complete` for finite pools, constraint and additive-cost budgets, exclusion/inclusion, missing-row and capacity leaves. Lists may contain duplicates; capacity counts their occurrences. Boundary examples reject forged missing/capacity leaves and accept the correct cost-budget cases. |
| Signed substitution and canonical columns | Closed: `GadgetSubstitution.evaluate_substitute`, `CanonicalColumns.canonical_substitution`, `canonical_gadget_on`, `all_helper_lower_bound_on`. Retained ports stay fixed on every assignment; anchors are explicit domain restrictions. These substitutions preserve decision semantics and row sizes, not witness counts automatically. |
| Catalogue-to-formula bridge | Closed: `TemplateBridge.reflection_sound`, `lower_bound`, `all_helper_lower_bound`. Exhaustive signed-triple reflection proves coverage of arbitrary signed triples, including repetition and tautological forms. Untrusted catalogue masks alone cannot establish this conclusion. |
| Four all-helper constraint bounds | Closed: `GlobalExamples.orExactOneAllHelpers`, `xorExactOneAllHelpers`, `orNAEAllHelpers`, `xorNAEAllHelpers`. The respective lower bounds are 3, 3, 3, 8 constraints for signed triples realizing the stated OR/XOR relation. Helpers may have any type. NAE has an explicitly retained false anchor. The decision lower bounds also constrain any exact/uniform-count construction satisfying the same decision relation. |
| Whole-formula NAE phase normalization | Closed: `GadgetSubstitution.nae_normalization` and `nae_phaseEquiv` prove the normalization premise for every signed NAE formula. Existing finite product/count theorems recover the anchored count by division by two. |
| Generic witness-choice exclusion | Closed: `RepresentationChecker.choose_complete`, `obstruction_sound`, `check_branch`, `check_sound`. Saturation/pruning and every fixed-size witness choice are justified; no constraint-count bound or supplied branch list is trusted. This proves soundness of the Lean engine, not refinement of the Python interpreter. |
| Complete catalogue representation | Closed: `CatalogueBridge.formula_representation` and `infeasible` bind complete signed-triple catalogues to actual formulas. Five catalogues are shared by eight kernel-checked fixed-slot exclusions. |
| Helper-count lower bounds | Closed for these interfaces: `RepresentationBounds.or_exactOne_helpers`, `xor_exactOne_helpers`, `xor_nae_helpers`. Three exact-one helpers are necessary for OR/XOR; anchored NAE XOR needs two ordinary helpers plus its reserved reference. `CatalogueBridge.to_decision` makes the same exclusions apply to every positive exact/uniform count contract. |
| Bit-vector/code counting convention | Closed: `BitCodes.equivalence` proves Boolean vectors equivalent to Fin(2^n) for every n, with encoding bounds and both inverse laws. Declared unused bits remain counted. |
| Uniform route composition | Closed: `UniformReduction.trans`, `trans_factor`, `WitnessEquiv.uniformTrans` and mixed-radix tag bijections. Factors use the actual intermediate instance; pure maps lift with factor one. |
| Independent private blocks | Closed: `PrivateBlocks.glue`, `glueUniform`, `glueExact`, `decision`, `count_uniform`, product enumeration/tag coding and recovery. Retained constraints and sound source projection are explicit, including zero blocks. `PrivateLayout` now supplies concrete CNF flattening; graph/arithmetic adapters remain open. |
| Concrete private CNF allocation | Closed: `PrivateLayout.private_index_injective`, `source_read`, `helper_read`, `emit_semantics`, `modelsEquiv`, `uniform`, `decision`, `emit_clauses`, `emit_occurrences` and `emit_width`. Structural IDs, both inverse laws, signed source wiring, empty/unused blocks and exact parameter sums are proved. The emitted predicate has no hidden source-validity condition. |
| Independent OR4 compiler optimality | Closed in the raw four-port independent-template class: `OR4Compiler.exact_optimal_in_class` and `strict_optimal_in_class` compare the actual forward-ID compiler with concrete emitted competitors. Exact (n+m,4m,10m), strict division (n+m+1,4m,10m); decision lower bounds, matching (n+m,2m,6m) emission and signed-wiring correctness are also proved. `FlatPadding.witnesses`/`count_factor` prove the one-global-bit contract. Cross-clause sharing/simplification and unrestricted algorithms remain outside the class. |
| Canonical Hamiltonian position encodings | Closed: `PermutationMatrix.witnesses`/`interleaved_semantics`, `FiniteCNF.reindexWitnesses`/`formulaWitnesses`, `HamiltonianMatrix.matrixWitnesses`, and `HamiltonianEncoding.reduction`/`threeReduction`/`count_eq`. Both ordinary target inverse maps, root/orientation clauses, wraparound adjacency and minimum-size false targets are proved. Covers the four canonical H01 variants; optional orbit variants and H02 splitting have separate closed rows below. |
| Hamiltonian exact parameters | Closed: `FinitePairCounts.pairs_length`, `HamiltonianBounds.descending_length`, `forbidden_arcs`, `large_parameters`, `prefix_helpers`, `rows_width` and `three_parameters`. With P=n(n-1)/2, Q=n(n-1)-A, orientation O and prefix E, N=n^2+E, M=2n+2nP+nQ+1+O+3E and L=2n^2+4nP+2nQ+1+2O+6E. Small graphs have (0,1,0). These are construction sizes, not Hamiltonian size lower bounds. |
| Rotation/reversal/dihedral products | Closed: `CyclicPositions.shift`/`opposite`, `InvolutionNormalization.witnesses`, and `TraversalSymmetry.rotation`/`reversal`/`dihedral`. Exact tags are k, a reversal bit, and phase*n+k. Both inverse laws are proved, with explicit n>=2/n>=3 and symmetric-adjacency premises. Fixed points and asymmetric reversal are retained counterexamples. |
| Noncanonical Hamiltonian matrices | Closed typed laws: `HamiltonianVariants.reduction`, `threeReduction`, `three_factor`, `large_parameters`, `prefix_helpers`, `three_parameters`, `recover_count`. Large directed rooted/unrooted factors 1/n and undirected rooted/unrooted factors 2/2n; the small false branch has factor one. Python registry factor programs and explicit source/tag codecs are admitted; both directions are cross-checked against these typed laws. |
| Undirected-to-directed H07 | The typed dispatcher checks exact counts and both public witness inverses for all branches. For normalized simple edge lists it selects the minimum-degree, least-labeled anchor, and the high-degree arc count uses the standard graph adjacency. The scoped replays compare the emitted targets, anchors and cycle normalization with Python. [Low-degree scope and minima](../research/hamiltonian_edge_support/H07_LOW_DEGREE.md) · [Complete typed dispatcher](../research/hamiltonian_guarded_ports/README.md#registered-dispatch-and-public-witnesses) |
| Native bidirected Hamiltonian cycles | Closed typed laws: `FiniteGraphCounts.arcWitnesses`/`doubled`, `BidirectedHamiltonian.reduction`, `parameters`, `recover_count`. Every source cycle has two target orientations, n'=n and m'=2m at n>=3; smaller graphs map to the empty directed graph. `vertex_optimum` proves only the n-vertex coordinate minimum under injective source-vertex retention. Python registry factor-two/tag admission is closed. Edge/unrestricted optimality remains open; H02 semantics and its uniform-template vertex bound are closed below. |
| One shared phase | Closed algebra: `PrivateBlocks.sharedPhase`, `shared_phase_count`; combine private factor q with one explicit global Bool to get q*2, not a phase per block. A concrete raw/normalized phase equivalence is required. |
| Additive layout bounds | Closed: `LayoutCosts.aggregate_lower`, `attained`, `constant_blocks`; explicit shared overhead and a proved layout decomposition are prerequisites. Nonadditive statistics and whole-route optimality are separate. |
| Generic width and OR4 helpers | Closed: `WidthObstruction.essential_clause`, `full_capacity_impossible`, `positive_helpers`, `strict_division_helpers`; `OR4Bounds.minimum_helpers`, `minimum_strict_helpers`, matching `exact_uniform`/`strict_uniform` constructions and exact parameters. Complete decision/exact/strict size minima are closed below. |
| Minimal-core/autarky engine | Closed: `MinimalCores.extract`, `autarky_extension`, `no_autarky`, deletion/sublist minimality, and `FiniteCores.check_correct`/`minimize_correct`. The actual finite minimizer uses a complete world inventory and returns an inclusion-minimal core; minimum cardinality is separate. |
| Retained-port OR4 size/count contracts | Closed: `OR4CoreBounds.decision_size_optimum` proves decision (5,2,6). `OR4Occurrence.exact_size_optimum` and `strict_size_optimum` prove exact (5,4,10) and strict-division (6,4,10), attained at q=2, over arbitrary helpers and every positive factor. `OR4Witnesses.exactWitnesses`/`strictWitnesses` give both ordinary-model inverse maps. |
| Private units, core capacity and omitted costs | Closed: generic variable-domain unit semantics and `forcedEquiv`, exact `clause_partition`/`occurrence_partition`, `PrivateUnit.fiberEquiv`/`count_factor`, `CoreCapacity.two_worlds`/`retained_helpers_two`, and `LayoutCosts.sublist_slack`. Declared free bits and zero-count cases are explicit. |
| Python refinement | Tested, not proved: actual fresh integer-ID clauses, witness encoders/decoders, declared codec, full witness fibers and boundary instances are compared with Lean. The Python interpreter is outside the formal proof. |
| Machine runtime and NP-completeness transport | Open: implement the concrete compiler/verifier in a specified machine model, prove its polynomial time and connect its language encodings to upstream completeness results. Polynomial serialized size and witness length do not supply these runtime proofs. |
| Remaining optimality and grid proofs | Open beyond the named cases: other strict-division helper minima and Pareto bounds, further representation/variable-fiber exclusions, graph/arithmetic gadget families, concrete primitive/layout adapters and whole-route optimality. The lower bounds are scoped gadget results, not global optimality of the 50 by 50 grid or arbitrary reductions. |
| Native solver / technique-transfer implementation | Open: refine module binding, explanation construction, mutable state, reconstruction and solver algorithms against the proved semantic contracts. Abstract witness transport alone does not prove an efficient implementation. |

The cover data/generators are untrusted inputs. Every accepted trace, all 4,096 signed triples per template, canonical matrix binding and resulting lower bound are checked by Lean. NAE XOR uses an exact dual LP witness: 16 forbidden assignments, at most two excluded by any eligible constraint, so seven constraints cannot suffice. NAE OR uses repeated rows to represent integral dual weights; the checker's list-occurrence accounting validates that use. No floating-point result enters the proof.

No full upstream Cook-Levin dependency graph is imported. Reviewed, licensed reuse and the adaptation of elementary size recurrences are documented in [UPSTREAM_REVIEW.json](UPSTREAM_REVIEW.json) and [NOTICE](NOTICE).

The representation checker additionally has 2,048 exhaustive tiny-library comparisons against naive formula-subset enumeration. All eight named exclusions are kernel proofs; the Python discovery node counts are untrusted metadata. The generic engine is catalogue-independent. The signed-triple bridge states the extra completeness assumptions needed for each family.

## Isolated OR4 recoding (2026-10-29)

Closed: actual source/target code predicates, finite bijection, Boolean-vector lift and semantics, exact counts, ordinary typed five/six-bit target equivalences, and generic predicate restriction. OR4Optimality.size_optimum and strict_size_optimum now prove simultaneous exact (5,3,6) and strict-division (6,3,6) minima for every arbitrary width-three target with 15q models, q positive. CNFCubes bridges actual clauses to subcubes without assuming normalization; UnitElimination proves the unit witness/tag bijection, factor-two count and strict occurrence decrease. The decision-only empty target (0,0,0) is also proved correct for this isolated satisfiable component. Open: concrete guarded Python allocation/refinement and retained-port/Pareto obligations. The full three-contract mathematical argument and exhaustive replay are in [or4_reencoding.md](../research/or4_reencoding.md); no full-grid optimality follows.

## Count spectra and OR5 (2026-10-29)

Closed: general partial-assignment counts, complement and inclusion-exclusion; arbitrary-CNF density gap; unrestricted exact/strict OR4 and OR5 variable minima; actual OR5 typed constructions, vectors, counts and matching variable optima; the full three-clause arithmetic exclusion and arbitrary unused-bit lifting. The sixteen finite arithmetic shards use kernel reduction. Closed additionally: the actual signed-clause support/signature count adapter, pairwise consistency and triple flags, polynomial syntactic coherence checking, tautology removal with declared bits preserved, compression coverage and coherent relabeling, and OR5Optimality.clause_minimum for every width-three CNF with 31q models and q positive. The matching four-clause construction makes this a full clause-coordinate optimum. Generic repeated-unit induction proves L>=8, or L>=9 if a unit occurs. Both ordinary typed exact/strict witness maps now use a shared CNFFreeBit contract. Closed finally: the four-binary exclusion, L>=9 for every positive factor, and complete simultaneous exact (6,4,9) and strict-division (7,4,9) minima. CNFDisjoint proves actual disjoint-coordinate model/count products; CNFComponentBounds proves the prime-divisor small-component obstruction; FourSetCuts proves the symbolic support split at six used variables. OR5Optimality instantiates these with the proved clause minimum, so no lower-bound premise remains unproved. The decision-only empty target is separately proved correct. Open: concrete guarded compiler layout/refinement, other retained-port compiler layouts and the previously recorded global obligations. [Symbolic proof](../research/or5_symbolic_proof.md).

## General OR-k and semantic gadget reversal (2026-10-29)

Closed in Lean: all-k OR model ranks/counts; exact N>=k+1 and strict N>=k+2 for k>=4; used/free-coordinate bijections and count factorization; used support/L>=k+1 and 3M>=k+1 for every positive integer multiplier; the even-arity arithmetic witness induction and doubling variable recurrence; full OR6 exact (7,3,7) and strict (8,3,7) simultaneous minima; generic dependent-tag reconstruction and weighted counting. No arbitrary-k optimal attainment is asserted.

Open: concrete recursive CNF layouts, full whole-instance isolated allocation/refinement, the semantic recognizer's row/variable frontend, gadget scheduling/solver-performance experiments, and further local/Pareto bounds. Generic unused-variable compression and the complete isolated OR5 signature/occurrence proof are closed. No whole-grid optimality upgrade follows. See [OR family](../OR_FAMILY.md), [counted reversal](../GADGET_UNFOLDING.md) and research entries RR010-RR015.

## All-arity recurrence (2026-10-29)

Closed: binary digit coverage and depth power interval; exact N=k+depth+popcount(k)-2 recurrence identity; M=N-R and near-linear size bounds; disjoint-union enumeration; generic 2m+1 ordinary-model bijection/count law; actual selector-CNF rows, semantics, parameters, general width preservation and full CNF-model equivalence. Open: recursive product/star assembly refinement, the Python rank/certificate frontend, universal optimality, and the previously recorded global obligations. The implementation is independently counted through arity 8192. [Full statement](../OR_RECURRENCE.md).

## Direct cycle splitting (2026-11-04)

| Area | Status |
|---|---|
| Direct H02 splitting | Closed: generic cyclic predecessor/degree-two forcing, root selection, induction over all triples, actual contraction permutation and both inverses, `DirectedSplit.reduction`/`count_eq`/`vertices`, including n<2 false targets. `TemplateCostBounds.split_parameters` and `small_parameters` now close the full large/small vertex and edge vectors. |
| Uniform cycle-template size | Closed: all simple labelled two-port tables classified and excluded; the nonport-neighbor argument forces two internal edges in any correct template. `TemplateCostBounds.simultaneous_optimum` proves the matching (3n,2n+m) minimum in the explicit identical-template/external-wiring class. Positive-uniform attainment allows factor one. Unrestricted and strict-factor attainment remain separate. |
| Generic template edge accounting | Closed: `TemplateEdgeCounts.witnesses`, `decode_encode`, `encode_decode`, `no_loops` and `edge_count` give internal-copy edges plus directed source arcs, preserving opposite arc directions under endpoint sorting. This holds for every simple template of order at least two, regardless of Hamiltonian correctness, and for empty/one-vertex sources. |


## Hamiltonian/TSP cost closure (2026-11-04)

Generic positive unsigned-width minimality and weighted-sum shift, below-minimum and tight-support laws are proved. Both H05Z zero/one and H05 positive metric ordinary-tour bijections, counts and complete parameters are proved. H05Z attains the complete unsigned-format payload minimum under injective source-vertex retention; H05 has a separate positive-alphabet bound assuming nominal cost capacity at least two and budget at least target order. This is not optimality over all metric encodings or arbitrary reductions. The existing native tight-support branch has a proved semantic witness equivalence; mutable implementation and performance remain open. [Complete statement and independent boundary evidence](../HAMILTONIAN_COSTS.md).


## Graph-subset dualities (2026-11-04)

All six direct clique/independent-set/vertex-cover maps now have arbitrary-size ordinary Boolean-subset bijections, finite count equality and full destination vectors for every signed threshold. Shared graph-complement cardinality, positive signed/common-field width minima and subtraction bit growth are proved. Retained-vertex/same-threshold format minima are separate from the stronger fixed-codec theorem: a graph independent of k, fixed labels/converter/bound map and pointwise correctness for all signed k force every offdiagonal adjacency bit. This proves matching edge counts and minimum fields in that class. Candidate witness inverses and factor-one uniqueness on positive instances are proved. Aggregate counts, a restrictive single threshold, alternate codecs, extra vertices and decision-only existence equivalence do not satisfy that class. [Statement, boundaries and limits](../SUBSET_DUALITY.md). Subset ILP closure is recorded below; arithmetic CNF and native mutable-state refinements remain open.


## Direct subset-to-ILP closure (2026-11-04)

All three base subset-to-ILP maps now have actual integer-matrix semantics, both ordinary witness inverses, exact counts and complete piecewise destination vectors in Lean. Shared signed sums, field folds, unordered constraints and empty/singleton resolution close the compact and literal-reference forms. Proved impossible/unique cases use globally minimal false/true target formats; vacuous cardinality rows are removed. The compact identity-row base is simultaneously no larger than its literal reference in variables, rows, nonzeros, both signed widths and dense payload. General row minima, alternate Boolean codecs, sparse formats, arithmetic CNF and native solver refinement remain open. [Statements, exact formulas and tests](../SUBSET_ILP.md). These component results do not close whole-grid optimality.


## Boolean ILP polarity and field-frontier closure (2026-11-04)

All six registered V03/V03U maps now have ordinary witness/count proofs and complete destination vectors under Boolean variable complementation. Shared proofs cover arbitrary masks and signed ILPs, exact fields from conflict-shape statistics, a one-bit RHS/graph-witness equivalence, matching conditional fixed-row minima, the complete cardinality-only field frontier and its dense-payload minimum. The actual default never increases reference dense payload; the unit mode has both fields at most two bits for every source. The prefix choice can miss an existing better mask, retained as a positive control. Other matrices/codecs, strict-factor minima, sparse formats, machine runtime and full-grid closure remain open. [Proofs, cases and exact formulas](../SUBSET_POLARITY.md).


## Joint arithmetic-cell closure (2026-11-05)

| Area | Status |
|---|---|
| Counted bounded exclusion | Closed: `WitnessCover.check_sound` checks every required witness choice and weighted cover leaf. `BoundedCatalogue` represents every raw signed/repeated row up to the stated width, preserves semantics with nonincreasing costs, and lifts checked exclusions to actual CNFs. Discovery is untrusted; incomplete searches never certify exclusions. |
| Concrete full-adder cell | Closed: `FullAdderCell` proves arbitrary signed/aliased input semantics, both ordinary witness inverses, counts, three fresh coordinates/ten clauses/thirty occurrences, arithmetic identity and the core `BitVec.adcb` connection. Strict division has an explicit independent Boolean tag, both inverse maps and count doubling. |
| Retained-port cell bounds | Closed: `FullAdderBounds` proves no decision encoding without a helper, no strict-factor encoding with at most one helper, and matching simultaneous M/L bounds at the minimum helper counts. Decision/exact attain (6,10,30); strict division attains (7,10,30). All five relation ports are retained and distinct, width is at most three, and the decoder projects them. The exact form dominates strict padding. |
| Remaining arithmetic layer | Closed for framed sequential programs, actual joint-word wiring, unsigned constant comparison and modular sum/comparison. Complete mixed-ILP row wiring is closed in `ILPFrontend`; full primitive/route refinement remains open. Minimum-variable cell bounds do not establish larger-helper M/L optima, width-four or alternate-codec optima, alias/constant-context optima, word optimality, machine runtime or whole-grid optimality. |

[Full statement, complete generated catalogues and independent boundary evidence](../ARITHMETIC_CIRCUITS.md).

## Checked-mask and count-format closure (2026-11-05)

Closed: SubsetChecked ordinary witness/count maps, complete actual-mask parameter vectors and dominance over the proved prefix for every proposal; matching graph certificate checker equivalence, independent/cover size spectra and constructive conditional mask optima; arbitrary signed-matrix isolated OR exact/strict N/M/field/payload minima, both ordinary witness codecs, and the actual edgeless-independent-set frontend's all-n count bridge and n>=2 attained coordinate minima. Decision elimination and constant-format minima are separate. [Checked masks](../CHECKED_MASKS.md), [ILP count bounds](../ILP_COUNT_BOUNDS.md).

Open: general NNZ minima and other encoding formats, a general optimal-mask algorithm, arithmetic-CNF and remaining family/layout adapters, native solver/technique-transfer refinement and whole-grid closure. The Python interpreter is outside the Lean proof. Matching independent-set/clique-partition certificates are supplied; their existence for every graph is not assumed. The positive 13-vertex greedy failure and cardinality-only field-frontier controls remain mandatory.


## Functional program and half-adder closure (2026-11-05)

| Area | Status |
|---|---|
| Arbitrary block composition | Closed: arbitrary source clauses, heterogeneous sequencing/concatenation, deterministic evaluation, original coordinates, both ordinary inverses, final assertions, exact/tagged counts and additive dimensions/M/L/widths. |
| Native half cell | Closed for arbitrary signed/aliased inputs: two fresh coordinates, six clauses, sixteen occurrences, arithmetic sum/carry law; complete independent small-model fixtures. |
| Half-cell template bounds | Closed minimum-variable Pareto points: (4,6,16) decision/exact, (5,6,16) strict, four retained distinct ports and width at most three. M/L minima are at these minimum dimensions; strict padding is dominated. |
| Implementation evidence | 65 programs, 2,424 exact/strict profiles, complete small source/tag/target worlds, both inverses, 955 positive strict pairs, 23 corruptions rejected and four certificates replayed. |
| Word/comparator refinement | Closed: actual signed/aliased old-coordinate joint-word loop, output indices, modular sum/overflow, constant comparison, modular sum/comparison, ordinary exact/strict inverse/count maps and closed parameters. Integer comparison requires no overflow. Cached vector evaluation equals the extensional encoder. |
| Mixed ILP and context optimization | Closed: repeated weighted-word construction, guarded-prefix composition and complete row/conjunction frontend in `WeightedWords`, `GuardedPrograms.concat` and `ILPFrontend`. Known-zero first carry and discarded last carry require optimized context proofs before word-optimality claims. |
| Further optimality | Larger-helper M/L frontiers, other widths/codecs, contextual sharing and unrestricted whole reductions remain open. |

[Statements, formulas, tests and prior art](../ARITHMETIC_CIRCUITS.md). The staged block/half proof copies are superseded by these canonical modules; their earlier receipts are historical evidence, not additional grid coverage.

## Complete mixed-ILP proof layer (2026-11-05)

The full signed ILP-to-SAT constructor now has universal Lean proofs for both clause-recognizing and arithmetic policies, raw/prefix-three modes, ordinary exact witness inverses and one global factor-two reference. Repeated weighted sums establish integer meaning from the chosen no-overflow capacity. Guarded concatenation preserves actual assertion/gate order; the hybrid compiler allocates a shared false bit exactly when needed. Full N/M/L polynomials and the exact raw maximum width include vacuous/false/free-variable branches. The actual default N/M/L and binary ID width are no larger than the arithmetic reference for every input; raw long-clause width is a separate tradeoff. These are constructor comparisons, not unrestricted optima.

The new implementation evidence distinguishes 2,820 complete tiny-target profiles, 1,676 complete-native-model-set profiles with sampled invalid worlds, and 24 cost-only profiles: 565 cases / 4,520 profiles, 41,728 source worlds, 493,859 target worlds, 35,316 ordinary inverse/model checks and 28 corruption guards. The exact and strict forms share each source case; 1,856 positive pairs show the strict count doubles, and 392 pairs remain zero. Huge ID headers are never assignment-enumerated. Exact dominates the strict free-bit reference, so no dominated primitive is registered. See the ILP/CNF guide for formulas and source links. Machine runtime, contextual word optimization, remaining family adapters and the whole k=50 closure remain open.

## All-helper projected clause-width closure (2026-11-14)

The retained half/full-adder and AND/OR/XOR relations now have a matching maximum-clause-width minimum of three for every coordinate-projected representation, with no helper-count bound. Exact positive and arbitrary positive-uniform fibers inherit the decision obstruction; actual pure and factor-two constructions attain the width bound. Complete-world prefix/wanted codec laws connect the existing adder catalogue contracts for all helper counts and positive requirements. Generic actual fiber enumeration, padding and coordinate reindexing supply reusable typed inverse/count transport. This proves the width coordinate in that class, not larger-helper M/L frontiers, nonlocal codecs, alias/constant-context minima or unrestricted transformation optima.

The canonical implementation checks execute both typed inverse maps in 14 complete cell profiles and 6,200 transport profiles over all 522 tiny normalized CNFs, including empty/false/free/aliased-boundary cases. There are 3,985 codec checks, with wide samples explicitly separated from complete small cases, and 45 corruption guards. See the projected-width guide for the exact scopes, source files and counts. The standard majority-closure argument carries no new mathematical novelty claim. Full k=50 proof closure remains open.

[Projected-width proof and evidence](../PROJECTED_WIDTH.md).


## Sum-only parity and helper-slice closure (2026-11-14)

The four-distinct-port width-three parity cell now has ordinary-CNF minimum-variable Pareto proofs: decision/exact (5,8,24), strict uniform (6,8,24) with forced factor two. At the one-helper minimum, every decision representation is automatically exact. Generic raw helper restriction, ordinary boundary/fiber bijections and the isolated-model clause bound are reusable. The signed/aliased native two-XOR sum-only program has both inverse/count/size proofs and exact canonical row correspondence. Larger-helper M/L tradeoffs, width-four or alternate decoders, contextual alias optima, complete endpoint word wiring and full k=50 closure remain open. The existing full word/ILP layout has not been replaced.

[Exact proof scope, parameters, prior art and independent boundary tests](../PARITY_SUM.md).


## Parameterized endpoint word and row proofs (2026-11-14)

The signed/aliased modular word constructor now has all-width semantics, ordinary exact/tagged witness/count maps, raw/framed N/M/L formulas and proved endpoint savings against the retained full-cell loop. A backend interface shares seeded accumulation and comparison proofs across both constructors; the reference instantiation equals the existing seeded emitter literally. The explicit modular Python word/row helper is independently checked. The registered default ILP constructor now uses the modular seeded accumulator. Shared mixed/hybrid frontend proofs, grouped costs, default low-width admission and reference dominance are complete. Larger-helper/context tradeoffs and whole-word/global optimality remain open. See [MODULAR_ILP.md](../MODULAR_ILP.md).

[Exact scope, vectors and implementation evidence](../WORD_ARITHMETIC.md).


2026-11-14 integration: [modular ILP backend and exact grouped vectors](../MODULAR_ILP.md) are now shared across reference/default constructors. The canonical two-bit modular-addition proof establishes the retained width-three private-variable minimum, with M/L, strict-factor minima and broader optima still open. RR020/RR021 record novelty as unestablished.


## Signed-ILP frontier and equality closure (2026-11-14)

Closed in the retained two-port XOR projection class: complete incomparable
(N,rows,NNZ,bA,bR,dense payload) decision/exact frontiers (2,2,4,2,2,12) and
(3,2,5,2,1,14); strict selectable uniform division has (3,2,4,2,2,16) and
(4,2,5,2,1,18), attained at factor two. Helper/row counts and signed fields
are unbounded. Ordinary exact/tagged codecs and all attaining parameters
are proved. This does not classify a prescribed q>2 or arbitrary decoders.

General signed equality and actual declared subset sum have one-bit-RHS
constructors, both ordinary inverses, exact/factor-two counts and complete
parameter/bit bounds. A generic free-bit ILP adapter shares the strict proofs.
The 2,542 paired profiles check 60,060 target worlds, 5,424 inverse pairs in
each direction and 22 corruption guards; the XOR family checks another 4,088
target worlds and 1,022 inverse pairs each, with 13 corruption guards.
General equality/knapsack optimality, sparse encodings, runtime and complete
k=50 proof closure remain open. [Scope](../PROJECTED_ILP.md), [equality](../UNIT_RHS.md).


2026-11-14 partition integration: six canonical shared modules prove the actual
packed partition-to-Subset Sum map, both ordinary inverses, normalized/raw count
conventions, full vectors, polynomial payload and coordinatewise reference
dominance. Generic Subset Sum normalization has minimum actual unsigned fields
and certified target>total false-format minima, preserving zero-weight free
choices. [Proof scope and all-world implementation checks](../SUM_NORMALIZATION.md).
The forward binary-tag constructor, remaining numeric adapters, machine runtime
and whole k=50 optimality/formal closure remain open.


2026-11-14 forward numeric promotion: 32 shared modules, 392 reviewed functional
declarations and four inductive type/constructors are now part of the canonical
source, dependency build and explicit axiom audit. Ordinary forward witness/count
proofs, zero-tag preservation, raw orientation division, complete emitted vectors,
polynomial payload and scoped constructor minima are included. The complete
three-free-bit positive-target encoded-field frontier is separate from general
transformation optimality. Canonical typed fixtures independently check all tiny
worlds and both inverse maps; the production forward emitter is still the older
reference. Current admission follows verification.json, not the historical staged
receipts. Production integration, general zero-block encodings, broader numeric
adapters, runtime and full k=50 closure remain open. [Scope](../PARTITION_FORWARD.md).


Forward production integration: PartitionPolicy and PartitionVectors prove the
actual default plan's ordinary inverses, counts, exact source-variable n/field/
payload cases, raw orientation recovery, polynomial payload and dominance
against the binary base portfolio. A direct free-three Partition block has
(7,2,14) instead of the composed (7,3,21), with complete 128-code inverse proofs.
The symbolic count theorem covers any matching weight vector; it avoids closed
constant-count normalization in elaboration. Native replay additionally compares
the registered Python encoder/decoder on every accepted source fixture and checks
the closed vector against actual typed output. Unrestricted minima, general
zero-block optimization, other adapters, runtime and complete k=50 remain open.
[Scope](../PARTITION_FORWARD.md).

The isolated three-free-bit positive Partition proof now derives unbounded
payload minima from small-dimension spectra and the positive field format.
Attainment is checked for raw and normalized exact and strict division.
The registered normalized branch has the matching 14-bit bound for any
witnessed positive uniform competitor. Its item and width frontier and
general-instance optimality remain open. [Scope](../research/partition_tags/PAYLOAD_PROOF.md).

The registered SAT and 3SAT positional Subset Sum variants have ordinary
witness inverses, exact count and destination vector proofs. Shared radix
and selection lemmas establish no carries across digits, exact packed order
and a polynomial payload. The slack bit minimum concerns a uniform word
covering the entire digit range. Contextual slack encodings, wider reductions
and machine runtime remain open. [Scope](../SAT_SUBSET_SUM.md).

The typed route compiler is now applied to 17 registered numeric compositions.
Its factor trace uses the actual intermediate instances. Canonical admission
requires the generated endpoints and options to match the registry, the new
axiom entries to pass, and the Lean/Python route profiles to agree.
[Scope](../NUMERIC_ROUTES.md).

## Path, prefix and numeric ordering batch (2026-11-24)

The canonical sources now include typed ordinary path-to-cycle inverses,
finite counts, destination sizes and the fixed-attachment optimum under
retained source vertices and edges. Exactly those paths whose endpoints
meet the root masks survive. This excludes strict expansion on positive
inputs in the nonconstant one-root format. The 90-profile independent
replay includes empty, tiny, false and multi-witness graphs.
[Graph scope](../research/hamiltonian_path_attachment.md).

The actual decision-only SAT-to-3SAT prefix compiler has a bidirectional
existence proof and exact \(n+S,m+S,L+2S\) coordinates. OR4 has 15 source
assignments and 24 target assignments, excluding integer division.
The gate definitions in the exact variant give the accepted canonical
extension used by the decision proof. Replay compares all target models
for both variants across 1,373 profiles. The retained OR-k grid and its
all-arity asymptotic helper and decision size bounds have separately
recorded written proofs. [OR grid](../research/retained_or/README.md).

Generic radix exchange, merge sorting and the shared item/target width
minimum are checked on the typed layout. SAT-to-Partition has a quartic
dense payload bound in both normalized and raw count conventions.
The mixed-radix prototype's production refinement and unrestricted
whole-reduction optimality remain open. Current admission follows the
canonical receipt. [Numeric scope](../NUMERIC_ROUTES.md) ·
[Ordering scope](../research/mixed_radix/README.md).

## Typed graph routes and selected attachments (2026-11-24)

The width-three SAT adapter preserves actual signed rows and IDs,
including the difference between decision and exact prefix compilation.
It connects the canonical Hamiltonian position layout to six generated
numeric routes. Three explicit positive-division compositions use the
actual traversal tags. The report records those compositions separately
from the registered exact route IDs.
[Proof and coverage](../NUMERIC_ROUTES.md).

The registered endpoint-sensitive Path-to-Cycle construction has count equality
on its declared simple graph domain, exact piecewise graph sizes and a
size comparison with universal attachments. Two root incidences are
minimal in the detected-endpoint cases among masks admitting a source
path on that instance. Other inputs and graph formats have separate
optimality obligations.
[Scope](../research/hamiltonian_path_attachment.md).

## Finite-table endpoints and routes (2026-11-24)

C06 preserves declared Boolean ports with a unique extension through
each prefix gate. C07 matches the registered table and tuple order.
Its ordinary witness map uses one tuple index per wide table, with
closed scope, domain, tuple and payload formulas. C08 forgets the arity
bound with identity witness maps. Four C09 codecs close the reverse
direction into SAT and 3SAT with source-coordinate N/M/L formulas and
a universal 3SAT width bound. These eight components verify 20
registered compositions. Replay checks both inverses and complete
small target worlds.

The retained one-hidden-variable OR class has attained decision,
exact and factor-q label and tuple minima even with extra labels
available. The retained helper-free one-hot block has attained clause
and literal minima and excludes strict division on positive domains.
Global clause sharing, alternate codecs, exact symbolic C09 width and
whole-route Pareto proofs remain open.
[Statements and verification](../research/finite_tables/CSP_TO_CNF.md).

## Graph-subset CNF endpoints and routes (2026-11-24)

The six V02 constructors have typed ordinary witness inverses and
source-coordinate N/M/L/width laws for all graph sizes and signed
thresholds. The zero-cap branch attains all CNF size minima for its
zero- and one-solution inputs. A strict divisor requires an additional
coordinate in the one-solution case. The former compiler remains a
Lean comparison reference. The registered map uses strictly fewer
variables on every nonempty zero-cap input.

The shared exact numeric and table endpoints discharge 15 registered
compositions. Direct CNF refinement replays 1,551 input profiles and
both output modes against the Python constructors. The active
cardinality optimality frontier, machine-time refinement and proofs
for the rest of the grid remain open.
[Statements and replay](../SUBSET_DUALITY.md#direct-maps-to-sat-and-3sat).

## Graph-mapping endpoints and routes (2026-11-24)

The six exact incidence maps and three binary-table maps have ordinary
witness inverses for directed or undirected inputs as applicable. The
six compact graph maps have explicit permutation-rank tags and recover
the exact source count by the instance-dependent factorial divisor.
The registered exact maps use the shared-anchor layout. All four
vertex/edge coordinates are proved in every branch, and the active
layout attains their minima in the separated-start two-attachment
class. The false format attains the one-vertex pattern lower bound
with an empty host. Fifty-one registered compositions use the shared
exact semantics.

The factorial layout retains its strict savings in both vertex orders.
Its pattern and host edge equations now have symbolic theorems and independent
Python replay. The factorial host census uses unordered cross-block pairs
and subtracts incompatible incidences. The graph-to-CNF batch covers all
30 registered GM07 variants, including both encoded widths and both relation
policies for binary labels. It proves ordinary count preservation and the
full destination vector. The local exclusion proof applies to independent
pairwise exclusions over fixed one-hot blocks. The binary selector is
nondominated among the two implemented pair formats on the helper, clause
and occurrence coordinates. The reusable unsigned-bound, terminal-three
and lowered functional-block proofs provide the variable layout and
unique extensions. Other graph layouts and broader route optimality
remain open.
[Statements and replay](../GRAPH_MAPS.md#lean-proofs-and-scope).

## Indexed Exact Cover (2026-11-24)

The registered X01 layout has an ordinary witness bijection in Lean.
The same construction proof accepts one agreement element per occurrence
and either orientation. For an inhabited local tuple block, any family of
private columns that passes every agreeing pair and separates every
disagreeing pair needs one column and at least the incidence cost of the
cheaper orientation. The one-column construction attains both bounds.

For X03, the signed inequality pair for each element preserves the indexed
row mask in both directions. Lean proves the destination dimensions, nonzero
count, signed widths and dense payload. For a separate exactly-one group
with frequency at least two, the local zero, unit and pair probes force
two rows, at least twice the frequency in nonzeros and two-bit signed fields.
The Python prototype achieves the local minima using a single row at
frequency one and a canonical false target when an element is missing.
All six registered outgoing CNF variants have Lean proofs of their ordinary
witness maps and exact variables, clauses, occurrences and width. The raw
automatic policy minimizes clauses and occurrences among independent choices
of helper-free and terminal-three blocks. Replay matched Python on 30,462
profiles with 498,228 source and 560,884 target valuations. The 49 larger
target profiles used complete Python model enumeration. The 28 exact
registry routes use the same typed witness maps. Their focused replay
matched 127 profiles, including complete target censuses on 90 and two
rejected corruptions. The composed graph, Partition and set-packing
fixtures use smaller source cases to keep the replay practical.
[Route audit](../results/exact-cover-canonical-routes.log).

The compact ILP emitter has a witness bijection, signed-field equations and
coordinatewise dominance over X03. Its smaller output was confirmed on
3,503 of 5,058 incidence matrices. The rectangular compiler has a local
witness bijection, exact size equations and a formal strict improvement
over the sequential layout at every frequency of 75 or greater. The sparse
preflight uses the same constructor for a live universe and an empty target
when an element is missing. Its live branch has a proved input-size bound.
The sparse X02 and compact X03 constructors are registered, with Lean
proofs of the implemented preflight refinement and exact size formulas.
The focused promotion audit covers 28 composed routes, 13 sparse cases,
5,058 ILP incidence matrices and 30,468 CNF profiles. The rectangular
allocator remains a prototype. Independent block minima and these layout
comparisons leave whole-instance and route optimality open.
[Focused promotion audit](../results/exact-cover-sparse-focused.json).
[Proof scopes, layouts and test cases](../research/exact_cover_columns/README.md).

## Directed feedback arc set count recovery

The registered GD02F layout consumes DeletionSatDivision.reduction, witnesses, count_law, recover_count, live_dimensions and strict_saving. Lean checks the typed witness product, the divisor-one false branch and the smaller live dimensions. DeletionSatPortOptimum.minimum provides the fixed-base symmetric-connector comparison. The focused production replay checks both codecs against complete small inventories. The unrestricted layout minimum and remaining composed routes stay open. [Focused replay](../results/graph-deletion-arc-division-production.json).

The reverse graph-only cover branch uses checked shape and guard certificates for triangle fans and directed ports, and a reciprocity check for bidirected graphs. Lean proves the accepted certificate witness equivalences, retaining the full labeled deletion inventory. Universal refinement of the Python candidate inference and verification of all CNF emission branches remain open. [Graph view audit](../results/graph-deletion-graph-views-lean.json).

The typed SAT composition proves both witness directions and evaluates the divisor on the actual output of the exact 3-CNF prefix. [Composition proof](../research/graph_deletion/DeletionSatDivisionRoute.lean).

## One-copy undirected deletion decisions

DeletionSatFanDecision supplies the actual repair, signed witness maps, decode-encode section, signed aggregate count identity, empty-clause counts and live dimensions for both GD02D fan variants. DeletionSatDecision.positive_bundle_minimum supplies the two-coordinate decision minimum for the fixed base with positive private fan widths. The rational identity recovers the source count from raw target witnesses while individual source fibers can be unequal. Graph-only parser refinement and broader layout minima remain open. [Typed codec and count law](../research/graph_deletion/DeletionSatFanDecision.lean).

The isolated replay compares 16 complete small target inventories and 56 Lean core repairs. The Python encoder and decoder round-trip all 32 source witnesses. [Focused replay](../results/graph-deletion-fan-decision-lean.json).
