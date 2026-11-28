# Numeric-family proof wave (2026-11-14)

Three existing numeric primitives share new universal ordinary witness/count
and full parameter proofs, including declared source widths and polynomial
signed-ILP payload bounds. A separate all-helper actual-matrix XOR row minimum
has exact and strict-factor attained clients. No complete numeric-instance or
whole-route optimality is inferred. [Scope and implementation checks](NUMERIC_ILP.md).

## K=50 closure and reusable proof program

Snapshot: 2026-11-14. Keep the selected family set at 50 while closing proof gaps. The [atlas](optimality_atlas.json) has 2,500 ordered cells and 328 registered primitives. Raw count recovery and explicitly named exact variants remain separate. This document does not declare the grid globally optimal.

## Closure layers

| Layer | Requirement | Current state |
|---|---|---|
| Semantics/counts | Actual witness maps, negative and positive fixtures, exact fibers/divisors and raw symmetry conventions | Supported family grid has counted Python evidence; only part has Lean proofs. |
| Parameters | Full destination vectors, bit widths, structural statistics and scenario assumptions | Executable formulas and tests exist; the fresh-prefix compiler vector is Lean-proved. |
| Components | Complete template, every allowed gadget represented, lower bounds and matching upper constructions | Four all-helper constraint lower bounds; eight fixed-slot exclusions; exact-one/NAE helper bounds; and OR4 helper-coordinate bounds with matching exact/division constructions are checked by Lean. Complete isolated OR4/OR5/OR6 exact/strict size minima, OR4/OR5 decision elimination, the complete retained-port OR4 decision/exact/strict vectors and actual witness maps are checked. Other families remain open. |
| Layouts/composition | Retained boundaries, disjoint private witnesses, shared references, arithmetic widths, exact cost accumulation | Generic composition/gluing and concrete private CNF flattening are proved. The actual OR4 compiler has independent-template exact/strict optima, decision bounds/attainment and one global division bit. Isolated/recursive compiler and remaining graph/numeric adapters remain open; the complete mixed-ILP arithmetic adapter is now proved. |
| Route frontier | Compare compatible direct and fallback constructions over feasible parameter regions | Registered-route coverage exists; complete best-known Pareto review and frontier proofs remain open. |
| Unrestricted optimality | Lower bound over every polynomial algorithm/encoding, beyond a chosen gadget or route class | Unproved. A local gadget minimum or shortest registered route does not supply this theorem. |
| Solver transfer | Sound partial-state deductions, compact explanations, count reconstruction and measured performance | Existing mechanisms provide a starting point. Full cross-domain technique coverage and performance gains remain research work. |

## Reuse unit

A reusable family description needs its boundary relation/decoder, finite or symbolic witness domain, three count contracts, parameter vector, allowed constraint signature, closure under substitution, layout/gluing assumptions, and component cost objectives. Proof evidence must state which of these hypotheses it discharges. Primitive and route records consume shared components; they must not copy or silently widen their scopes.

A focused Lean audit verifies S01, the direct 3SAT-to-Independent Set map. The reusable block transversal proof establishes the exact threshold and both witness inverses. The checked parameter vector includes the closed clause-width row counts and every destination field. RR039 adds simultaneous local vertex and edge minima for decision and every positive uniform factor, with exact parsimony at one. The smaller first-true compiler has Python replay. [Scope and proofs](research/local_clause_graphs/README.md).

The SAT-to-subset and indexed packing batch checks S01, SM01 and SM02 and 64 additional exact registered compositions, including 50 that use S01. Replaying the compositions covers 322 source profiles and both witness directions on complete small outputs. The focused and canonical receipts track their respective verification snapshots. RR040 proves the packing size minima within the fixed-row, pair-faithful class on triangle-free graphs or with elements used in at most two rows. [Scope and coverage](SET_MATCHING.md).

The indexed Exact Cover batch proves X01, X03 and all six X02 witness and size maps, with 28 typed route compositions. It checks the private agreement-column and separated binary ILP group minima and the helper-free exactly-one CNF minimum. The registered X02 and X03 compilers now use the Lean-checked sparse preflight for binary-length universe bounds. The compact X03 layout has scoped dominance and signed-size proofs. The rectangular CNF candidate has exact witness proofs and constructor comparisons. [Exact Cover scope](research/exact_cover_columns/README.md), [focused promotion audit](results/exact-cover-sparse-focused.json).

The refreshed full-library audit passed with 6,380 declarations and 12,517,349 cross-language valuations, including the promoted Exact Cover reductions. Its peak commit was 1,495,105,536 bytes under a 1.9 GB job cap. The canonical source and axiom receipt check passed separately. [Full receipt](formal/verification.json), [receipt check](results/sparse-cover-canonical-receipt-check.log).

The follow-up run passed the broad 336-test suite and all 21 integrity tests. [Follow-up log](results/sparse-cover-canonical-followups.log).

Laminar Exact Cover supplies a polynomial rank codec and a concrete scenario where division is useful. At count 21, Lean proves all five exact ILP size points, their pairwise incomparability, and coverage of every strict target by the factor-three point or a smaller exact encoding. The dense payload minima are 12 bits for exact, 16 bits for one-row exact and seven bits for strict division with 63 target models. The 144-declaration audit compares six target layouts and 105 ordinary words with Python. The CNF frontier's Lean proof and the general source-ranker refinement remain open. [Scope and formulas](LAMINAR_RANK.md), [frontier audit](results/exact-cover-laminar-frontier-lean.json).

The graph-deletion batch shares a tight-cover repair argument across three GD02 adapters. Two private deletions per uncovered edge suffice for exactness. One suffices for decision, with explicit fractional count ratios. The production solver and reverse 3-CNF compiler recognize checked compact layouts, with full counting and reverse reconstruction on 2,072 mixed-bundle outputs. The focused Lean audit now composes the three GD02 proofs with the existing typed prefixes on 17 registered fallback routes each. It checks both witness inverses and factor one for all 51 routes. [Layouts and bounds](GRAPH_DELETION.md#smaller-bundles-under-a-tight-cover-bound), [composition audit](results/graph-deletion-sat-source-lean.json).

The three mixed-bundle GD02 reductions use one copy everywhere except unused-variable pairs. Lean verifies the certificate, isolation of unused variables, witness inverses, size formulas and the signed empty-clause branch. The layout is at most as large as the former uniform construction on every live input and strictly improves 1,552 of 3,124 replay profiles. The end-to-end audit covers 33 labeled targets, 27 complete witness sets and 66 round trips against the registry. The primitive and composed parameter ledgers use the smaller dimensions. All 21 deletion-family tests and 312 positive and negative boundary audits of 156 affected routes pass. The production graph-only parser proof remains open. [Local-tuple argument](GRAPH_DELETION.md#one-copy-sat-layout), [SAT source audit](results/graph-deletion-sat-source-lean.json), [production audit](results/graph-deletion-production-audit.log).

The one-copy decision alternatives have Lean-checked correctness and simultaneous size minima in the fixed-base positive-bundle classes. The three one-copy variants have 33 labeled replay targets and 27 complete inventories. Registration of the smaller decision alternatives remains open. [Decision proof](research/graph_deletion/DeletionSatDecision.lean).

The undirected fan has 54 audited Lean declarations covering emitted adjacency and sizes, decision equivalence, and zero-extension and restriction at a tight cover bound with two copies per edge. Lean checks the zero-copy decision counterexample and one-copy extra witness for both forest and bipartite deletion. Labeled Python replay covers nine outputs and 193 core words. [Fan audit](results/graph-deletion-fan-lean.json).

The directed port and isolated tag audit checks 78 declarations. It covers labeled graph sizes, decision equivalence with one connector and exact witness maps with two connectors at a tight cover bound. For the isolated four-cycle it proves the exact factor-two codec on ordinary arc-deletion words. Python replay checks nine directed layouts, 193 core words and all four tag words. [Port and tag audit](results/graph-deletion-ports-lean.json).

The whole-graph directed FAS proof exchanges connector cuts with designated cuts and composes the isolated tags for any number `A` of unused normalized variables. Lean derives exact division by `2^A`, the divisor-one empty-clause case, and simultaneous savings of `2A` vertices and `4A` arcs at the same budget. The audit compares eight complete target inventories and 104 tagged round trips with Python. Registration, the graph-only parser proof and the remaining typed route chains are open. [Division proof](research/graph_deletion/DeletionSatDivision.lean) · [Division audit](results/graph-deletion-division-lean.json).

The directed FAS fixed-base exact minimum is also proved. The witness product allows arbitrary positive symmetric bundle widths and gives one independent tag per thin unused-variable pair. For satisfiable sources, any such pair makes the target count exceed the source count. Keeping the direct connector on every edge and adding one detour per direction only on unused-variable pairs attains the simultaneous minimum `(2N+2A, N+2M+4A, K)`. Decision and recoverable division attain `(2N, N+2M, K)` in the same class. The mixed-profile replay checks eight complete candidate inventories, eight exact reference inventories and 46 tagged round trips. [Lower bound](research/graph_deletion/DeletionPortLayout.lean) · [SAT specialization](research/graph_deletion/DeletionSatPortOptimum.lean).

The fixed-base exact minima for feedback vertex set and odd cycle transversal are proved on satisfiable inputs. The shared construction cuts a thin unused-variable satellite in place of its designated core vertex to obtain a witness outside the image of all ordinary covers. This forces the second satellite and gives the attained vector `(N+M+A, 3M+2A, K)`. Decision attains `(N+M, 3M, K)`. Lean proves the tight satellite inventory and one-cut classification for every thin pair. The replay checks 16 complete mixed inventories, 16 exact references and 40 extra masks. [Fan minimum](research/graph_deletion/DeletionSatFanOptimum.lean) · [Cut inventory](research/graph_deletion/DeletionFanInventory.lean).

The undirected witness product now proves rational count recovery for any number `B` of thin unused-variable pairs on live sources. The two tagged spaces have sizes `2^B × T` and `3^B × S`. A parity argument excludes an integer divisor on positive instances with `B>0`. The replay checks 156 tagged round trips against complete mixed and exact inventories in both domains. [Count law](research/graph_deletion/DeletionSatFanCounts.lean) · [Count audit](results/graph-deletion-fan-counts-lean.json).

The new `RepresentationChecker` accepts only finite world/constraint predicates and fiber bounds. It has no problem-name dispatch. `CatalogueBridge` supplies signed-triple completeness; another target signature needs its own bridge. Eight exclusions use five shared catalogues. Checked prefix lemmas divide computation without changing the theorem. `BitCodes` supplies one arbitrary-width declared-bit convention for current and future counting adapters.

The atlas lists component theorem names, positive-contract scope and consuming primitives. `kernel_checked_component` means current Lean evidence for that component. Whole-primitive and whole-route optimality remain explicit separate fields. Strict-division helper minima are not inferred from an exact/decision helper lower bound.

## Next proof batches

The [clausal ILP frontend](ILP_CNF.md) closes the signed normalization and single-clause branch, including exact raw/3-CNF counts and ordinary competing-clause occurrence bounds. The [joint full-adder and half-adder cells](ARITHMETIC_CIRCUITS.md) have ordinary witness/count/parameter proofs and minimum-variable Pareto points in their distinct retained-port width-three template classes, for decision, exact and strict division contracts. The full adder is the shared arithmetic default, using three helpers/10 clauses/30 occurrences. The native half adder uses two/6/16. Reusable framed programs now prove heterogeneous concatenation, retained indices, arbitrary old clauses, final assertions, both ordinary inverses and additive sizes/counts. The strict division references are dominated and remain outside the production frontier. Actual word wiring, constant comparison and modular sum/comparison now have universal semantics, ordinary exact/strict inverse/count maps and closed parameters. Integer sum comparison requires no overflow. Repeated weighted-word and mixed-row layouts are now closed; next specialize the first/last cells before word-optimality claims. Raw and direct prefix-to-SAT forms retain their maximum-width tradeoff; arithmetic remains an unregistered comparison reference for recognized single-clause rows. Universal `ILPFrontend` proofs now close the mixed-row semantics/count/size obligations; finite checks separately validate the Python implementation.

1. Boolean/counting family: isolated OR4/OR5/OR6 and retained-port OR4 simultaneous minima are closed. Concrete private CNF allocation now proves structural IDs, signed wiring, model gluing and exact M/L sums. The actual OR4 forward compiler is optimal in the independent raw-template class: exact (n+m,4m,10m), strict division (n+m+1,4m,10m); decision bounds/attainment are (n+m,2m,6m). One global free tag is sufficient and necessary within the stated strict class. [Proof and scope](research/or4_compiler_layout.md). Guarded isolated and recursive layouts remain open.
2. Finish helper-count/count-spectrum exclusions and Pareto transport, including signed-boundary relabeling and raw/reference adapters. Require a matching construction before reporting an optimum.
3. Canonical H01 SAT/3-CNF proofs are closed. Rotation/reversal/dihedral tags now close the typed n/2/2n count laws and parameter maps for noncanonical matrices. Native H04D has a factor-two bijection, n'=n/m'=2m sizes and an n-vertex lower bound under injective retention. [Symmetry proof and scope](research/hamiltonian_symmetry_proof.md). The seven proved source-factor/tag contracts are admitted to the Python registry, including mixed-radix runtime composition. H02 now has arbitrary-size forced-path contraction, both ordinary witness inverses and exact counts. Its simultaneous (3n,2n+m) vertex/edge vector is optimal in the explicit uniform simple port-template class. The generic internal-edge/source-arc bijection and complete H02 parameters are closed. Next refine port gadgets. [H02 proof and scope](research/hamiltonian_split_proof.md). H04D edge optimality and unrestricted graph optima remain open; the H02 edge bound is proved only in its explicit template class.
4. Unsigned width minimality, generic weighted-cost normalization and tight-budget support equivalence are now closed. H05Z/H05 have ordinary-tour bijections and full parameter vectors. Their complete-format payload frontiers are proved under retained-vertex assumptions; positive two-cost output has separate capacity/budget hypotheses. Ordinary routes now use the smaller one-bit form, with positive metric reference routes retained. [Proof and scope](HAMILTONIAN_COSTS.md). Next formalize TSP arithmetic-CNF layouts and finite-domain capacities without widening these bounds.
5. Propagate proved components through primitive adapters and route programs; compare compatible scenario frontiers. Preserve every unresolved cell obligation.

Technique transfers should use the same semantic interfaces: completion sets, mapped assumptions, a sound reason/certificate, a target-domain explanation, reconstruction/count accounting and a scheduling policy. Test usefulness on held-out benchmark families and record explanation size and checking cost as well as solver time. Correct transport and improved solving performance are separate results.

After this K=50 milestone, use the agreed [family hub-and-spoke strategy](HUBS.md): roughly 30-node subfamilies, dense local squares where useful, reviewed directed hub bridges, and retained direct Pareto shortcuts. Current routing remains unchanged until that stage.

The [isolated OR4 recoding](research/or4_reencoding.md) now has a written three-contract size proof, Lean-checked witness codec/arithmetic cores, independent exhaustive lower-bound replay and an experimental guarded whole-formula compiler. Its exact vector (5,3,6) changes the boundary codec, demonstrating why the retained-port four-clause theorem is not unrestricted optimality. The full isolated minimum/support proof is now Lean checked, including actual typed exact/strict witness maps; the guarded compiler layout remains open. [Novelty candidates and prior art](RESEARCH_RESULTS.md) are tracked separately.

The isolated OR5 follow-up now has unrestricted variable-coordinate optimality theorems in Lean, matching exact/strict typed CNFs and a checked witness codec. The complete three-clause arithmetic exclusion and unused-bit lifting are kernel checked. The full CNF-to-signature adapter and unrestricted four-clause minimum are now proved, including raw tautology/repetition and unused-bit cases. The final four-binary gate and full nine-occurrence minimum are now proved symbolically for all declared universes and every positive multiplier; the experimental OR4/OR5 compiler has complete finite tests and exact parameter maps. These local results do not upgrade all family cells to global optima. [RR009 and evidence](RESEARCH_RESULTS.md#rr009-isolated-or5-recoding-and-size-minima).

## General OR-k and semantic gadget reversal (2026-10-29)

Closed in Lean: all-k OR model ranks/counts; exact N>=k+1 and strict N>=k+2 for k>=4; used/free-coordinate bijections and count factorization; used support/L>=k+1 and 3M>=k+1 for every positive integer multiplier; the even-arity arithmetic witness induction and doubling variable recurrence; full OR6 exact (7,3,7) and strict (8,3,7) simultaneous minima; generic dependent-tag reconstruction and weighted counting. No arbitrary-k optimal attainment is asserted.

Open: concrete recursive CNF layouts, full whole-instance isolated allocation/refinement, the semantic recognizer's row/variable frontend, gadget scheduling/solver-performance experiments, and other local optimum/Pareto bounds; retained-port OR4 occurrence minima are closed. Generic unused-variable compression and the complete isolated OR5 signature/occurrence proof are closed. No whole-grid optimality upgrade follows. See [OR family](OR_FAMILY.md), [counted reversal](GADGET_UNFOLDING.md) and research entries RR010-RR015.

## Recurrence without further bounded search

The [all-arity isolated OR recurrence](OR_RECURRENCE.md) now gives a canonical signed 2-CNF forest with N=k+floor(log2(k))+popcount(k)-2, M=N-R and L=2M. Its cost/depth and typed successor model/size theorems are Lean checked; full recursive implementation refinement and unrestricted optimality remain open. The construction-state frontier includes isolation pin count R: RR014 records a terminal dominance reversal after extension. These are local family improvements, with no whole-grid optimality upgrade.


## Graph-subset dualities (2026-11-05)

All six direct clique/independent-set/vertex-cover maps now have arbitrary-size ordinary Boolean-subset bijections, finite count equality and full destination vectors for every signed threshold. Shared graph-complement cardinality, positive signed/common-field width minima and subtraction bit growth are proved. Retained-vertex/same-threshold format minima are separate from the stronger fixed-codec theorem: a graph independent of k, fixed labels/converter/bound map and pointwise correctness for all signed k force every offdiagonal adjacency bit. This proves matching edge counts and minimum fields in that class. Candidate witness inverses and factor-one uniqueness on positive instances are proved. Aggregate counts, a restrictive single threshold, alternate codecs, extra vertices and decision-only existence equivalence do not satisfy that class. [Statement, boundaries and limits](SUBSET_DUALITY.md). Subset ILP closure is recorded below; arithmetic CNF and native mutable-state refinements remain open.


## Direct subset-to-ILP closure (2026-11-05)

All three base subset-to-ILP maps now have actual integer-matrix semantics, both ordinary witness inverses, exact counts and complete piecewise destination vectors in Lean. Shared signed sums, field folds, unordered constraints and empty/singleton resolution close the compact and literal-reference forms. Proved impossible/unique cases use globally minimal false/true target formats; vacuous cardinality rows are removed. The compact identity-row base is simultaneously no larger than its literal reference in variables, rows, nonzeros, both signed widths and dense payload. General row minima, alternate Boolean codecs, sparse formats, arithmetic CNF and native solver refinement remain open. [Statements, exact formulas and tests](SUBSET_ILP.md). These component results do not close whole-grid optimality.


## Boolean ILP polarity and field-frontier closure (2026-11-05)

All six registered V03/V03U maps now have ordinary witness/count proofs and complete destination vectors under Boolean variable complementation. Shared proofs cover arbitrary masks and signed ILPs, exact fields from conflict-shape statistics, a one-bit RHS/graph-witness equivalence, matching conditional fixed-row minima, the complete cardinality-only field frontier and its dense-payload minimum. The actual default never increases reference dense payload; the unit mode has both fields at most two bits for every source. The prefix choice can miss an existing better mask, retained as a positive control. Other matrices/codecs, strict-factor minima, sparse formats, machine runtime and full-grid closure remain open. [Proofs, cases and exact formulas](SUBSET_POLARITY.md).


## Checked mask and dense-format follow-up (2026-11-05)

The actual six subset-to-ILP adapters now use two checked polynomial greedy proposals. Ordinary witness/count maps, full actual-mask vectors and dominance over the prefix are proved for every proposal. Accepted one-bit masks attain fixed-row optima. Matching independent-set/clique-partition certificates have a Boolean checker equivalence, exact size spectra and constructive conditional mask optima; a positive 13-vertex greedy failure remains explicit. [Checked masks](CHECKED_MASKS.md).

Isolated OR counts give arbitrary-matrix dense Boolean ILP N/M/field/payload minima: exact (k,1,1,1,k+1), strict division (k+1,1,1,1,k+2), k>=2. Both ordinary witness codecs attain them. The actual edgeless-independent-set/threshold-one frontend has an all-n count bridge and attains exact coordinates at n>=2. Decision elimination has a separate constant-format minimum. NNZ, other graph regimes, sparse formats, machine runtime and full-grid closure remain open. [Bounds and proof](ILP_COUNT_BOUNDS.md). Shared arithmetic-CNF and remaining family semantic adapters take priority after this batch.

## Complete mixed-ILP proof layer (2026-11-05)

The full signed ILP-to-SAT constructor now has universal Lean proofs for both clause-recognizing and arithmetic policies, raw/prefix-three modes, ordinary exact witness inverses and one global factor-two reference. Repeated weighted sums establish integer meaning from the chosen no-overflow capacity. Guarded concatenation preserves actual assertion/gate order; the hybrid compiler allocates a shared false bit exactly when needed. Full N/M/L polynomials and the exact raw maximum width include vacuous/false/free-variable branches. The actual default N/M/L and binary ID width are no larger than the arithmetic reference for every input; raw long-clause width is a separate tradeoff. These are constructor comparisons, not unrestricted optima.

The new implementation evidence distinguishes 2,820 complete tiny-target profiles, 1,676 complete-native-model-set profiles with sampled invalid worlds, and 24 cost-only profiles: 565 cases / 4,520 profiles, 41,728 source worlds, 493,859 target worlds, 35,316 ordinary inverse/model checks and 28 corruption guards. The exact and strict forms share each source case; 1,856 positive pairs show the strict count doubles, and 392 pairs remain zero. Huge ID headers are never assignment-enumerated. Exact dominates the strict free-bit reference, so no dominated primitive is registered. See the ILP/CNF guide for formulas and source links. Machine runtime, contextual word optimization, remaining family adapters and the whole k=50 closure remain open.

## All-helper projected clause-width closure (2026-11-14)

The retained half/full-adder and AND/OR/XOR relations now have a matching maximum-clause-width minimum of three for every coordinate-projected representation, with no helper-count bound. Exact positive and arbitrary positive-uniform fibers inherit the decision obstruction; actual pure and factor-two constructions attain the width bound. Complete-world prefix/wanted codec laws connect the existing adder catalogue contracts for all helper counts and positive requirements. Generic actual fiber enumeration, padding and coordinate reindexing supply reusable typed inverse/count transport. This proves the width coordinate in that class, not larger-helper M/L frontiers, nonlocal codecs, alias/constant-context minima or unrestricted transformation optima.

The canonical implementation checks execute both typed inverse maps in 14 complete cell profiles and 6,200 transport profiles over all 522 tiny normalized CNFs, including empty/false/free/aliased-boundary cases. There are 3,985 codec checks, with wide samples explicitly separated from complete small cases, and 45 corruption guards. See the projected-width guide for the exact scopes, source files and counts. The standard majority-closure argument carries no new mathematical novelty claim. Full k=50 proof closure remains open.

[Projected-width proof and evidence](PROJECTED_WIDTH.md).
## Seeded arithmetic progress (2026-11-14)

The reusable seeded weighted-word and row constructors now have Lean semantics, exact/strict count maps, parameter formulas and a proved 3W/10W/30W saving per nonempty row against the old reference. The Python helper has an independent complete small-model bridge. This is relative construction improvement, not an unrestricted optimum. The complete registered default now uses the modular seeded layout, with low-width admission, aggregation and production-parameter proofs. Further contextual simplifications remain open. [Exact scope](SEEDED_ARITHMETIC.md).



## Sum-only parity and helper-slice closure (2026-11-14)

The four-distinct-port width-three parity cell now has ordinary-CNF minimum-variable Pareto proofs: decision/exact (5,8,24), strict uniform (6,8,24) with forced factor two. At the one-helper minimum, every decision representation is automatically exact. Generic raw helper restriction, ordinary boundary/fiber bijections and the isolated-model clause bound are reusable. The signed/aliased native two-XOR sum-only program has both inverse/count/size proofs and exact canonical row correspondence. Larger-helper M/L tradeoffs, width-four or alternate decoders, contextual alias optima, complete endpoint word wiring and full k=50 closure remain open. The existing full word/ILP layout has not been replaced.

[Exact proof scope, parameters, prior art and independent boundary tests](PARITY_SUM.md).


## Parameterized endpoint word and row proofs (2026-11-14)

The signed/aliased modular word constructor now has all-width semantics, ordinary exact/tagged witness/count maps, raw/framed N/M/L formulas and proved endpoint savings against the retained full-cell loop. A backend interface shares seeded accumulation and comparison proofs across both constructors; the reference instantiation equals the existing seeded emitter literally. The explicit modular Python word/row helper is independently checked. The registered default ILP constructor now uses the modular seeded accumulator. Shared mixed/hybrid frontend proofs, grouped costs, default low-width admission and reference dominance are complete. Larger-helper/context tradeoffs and whole-word/global optimality remain open. See [MODULAR_ILP.md](MODULAR_ILP.md).

[Exact scope, vectors and implementation evidence](WORD_ARITHMETIC.md).


2026-11-14 integration: [modular ILP backend and exact grouped vectors](MODULAR_ILP.md) are now shared across reference/default constructors. The canonical two-bit modular-addition proof establishes the retained width-three private-variable minimum, with M/L, strict-factor minima and broader optima still open. RR020/RR021 record novelty as unestablished.


2026-11-14 numeric integration: complete retained-port XOR signed-field Pareto
proofs and attained exact/strict ordinary maps are now canonical. General
signed equality/declared subset sum and the generic ILP free-bit adapter share
ordinary inverse/count/parameter proofs and complete-world native fixtures.
These add three scoped components, not whole-grid optimality or new primitives.
[Frontier](PROJECTED_ILP.md), [equality](UNIT_RHS.md).


2026-11-14 partition integration: six canonical shared modules prove the actual
packed partition-to-Subset Sum map, both ordinary inverses, normalized/raw count
conventions, full vectors, polynomial payload and coordinatewise reference
dominance. Generic Subset Sum normalization has minimum actual unsigned fields
and certified target>total false-format minima, preserving zero-weight free
choices. [Proof scope and all-world implementation checks](SUM_NORMALIZATION.md).
The forward binary-tag constructor was integrated in the later shared-forward
wave below. Remaining numeric adapters, machine runtime and whole k=50
optimality/formal closure remain open.


## Shared forward numeric promotion (2026-11-14)

Thirty-two first-party modules now put ordinary nonnegative Subset Sum to
positive Partition codecs, zero-choice preservation, actual fields/payload,
scoped single-anchor and binary-tag base minima, balanced dilation and raw
orientation division in the canonical build. Generic two-sided counted spans
supply reusable witness-backed count transport. The fixed three-free-bit
positive-target field frontier has both attained pure points and a complete
lower bound against every positive integer uniform expansion. It is a counting
frontier, not a decision-only optimum or a compulsory strict-only frontier.

The normal replay now checks 4,081 accepted typed maps, 587,406 source/target
worlds including the three fixed references, and 46 corruption controls. The
original 396 explicit audit entries and the 52 production-policy entries are
part of the main canonical total; historical staging receipts add no coverage.
The registered forward Python emitter now uses the typed policy, with a direct
(7,2,14) free-three Partition block and exact source-based vectors. The old
ternary reference is explicitly frozen. Wider arithmetic/context frontiers, remaining primitive/route adapters,
runtime/native solver refinement and complete k=50 closure remain open.
[Exact statements, formulas and exclusions](PARTITION_FORWARD.md).


The production forward wave adds 52 explicit audit entries: a direct fixed
Partition codec, the total default policy and generic parameter formulas,
including equal-size field/payload selection. Current admission follows the
canonical receipt. Its 823 production profiles are compared to typed output,
closed vectors and both ordinary maps; all 46 corruption controls must reject.
A separate bounded gadget search checks 3,431 sorted profiles and 297,726 worlds.
Its direct 14-bit point is an improvement over the 21-bit composed reference,
not an unrestricted optimum claim. [Record](RESEARCH_RESULTS.md#rr027-direct-positive-partition-block-and-composition-context).

The subsequent Lean proof establishes dense payload minima for the isolated
three-free-bit source. It treats decision, exact and strict-division contracts
and both raw and normalized target counts. The normalized registered branch
attains its 14-bit minimum. The coordinate Pareto frontier and general-instance
optimality remain open. [Proof](research/partition_tags/PAYLOAD_PROOF.md).

The SAT and 3SAT positional bridge to ordinary Subset Sum now has typed
witness bijections, an exact counting law, exact output parameters and a
polynomial payload bound. The proof reuses finite witness indexing and
positional arithmetic. Current admission follows the canonical receipt.
[Proof and cases](SAT_SUBSET_SUM.md).

The numeric family now has a typed route compiler with witness composition,
positive multiplicities computed on the intermediate instances, and a
count recovery theorem. It supports 17 generated exact routes across six
domains and the separate raw SAT-to-Partition division adapter.
Current admission follows the canonical receipt. Size optimality for these
complete routes remains open. [Scope and replay](NUMERIC_ROUTES.md).

The retained-graph Hamiltonian Path-to-Cycle format has a written
optimality proof for fixed root attachments. Directed and undirected
chain probes force every root incidence for decision equivalence, and
cutting the root gives the exact witness bijection. The cut also excludes
strict expansion in the one-root format for large instances. The
arbitrary-order refinement is in the canonical source. Its standalone
audit and 90-profile Python replay passed. Current admission follows
the canonical receipt.
[Proof and boundary replay](research/hamiltonian_path_attachment.md).

The actual decision-only SAT-to-3SAT prefix encoding has an arbitrary-CNF
Lean soundness/completeness proof, exact variable/row/occurrence counts,
and an OR4 counterexample to an integer count divisor. The replay checks
1,373 profiles against the registered decision and exact encoders. The
numeric batch also has a composed quartic payload bound for SAT to
Partition in both count conventions, plus reusable mixed-radix order
and bit-width proofs. The clause layout's production promotion remains open.
[Numeric scope](NUMERIC_ROUTES.md) · [Ordering scope](research/mixed_radix/README.md).

## Width-three endpoint and attachment closure

The finite width-three endpoint preserves the emitted variable IDs and
clause order. It connects the existing Hamiltonian position encodings to
six registered exact routes, bringing the graph and numeric route batches
to 23 exact IDs. Three separately tested traversal compositions retain
their source-dependent multiplicities. A proof of equality to the ordinary
positive Partition map allows the replay to skip zero-weight recoding
when there are no zero weights. [Route proofs and replay](NUMERIC_ROUTES.md).

The endpoint-sensitive Path-to-Cycle candidate now has arbitrary-order
witness bijections, exact root-incidence counts, and size dominance over
the universal attachment. The two-root-incidence minimum applies to the
positive cases where both directed endpoints are detected or two
undirected leaves are present. Other input-dependent masks and broader
graph formats have open optimality obligations.
[Attachment proofs](research/hamiltonian_path_attachment.md#detected-endpoints).

## Finite-table route wave

The finite-CSP and binary-CSP endpoints close eight exact primitives
and 20 registry-matched compositions, including six outbound routes
to the numeric problems. The C07 emitter now matches the original
table and tuple order, with closed scope, domain and payload formulas.
C09 proves both ordinary witness inverses, all source-coordinate
N/M/L formulas and the 3SAT width bound.

For an OR with \(k\) distinct retained ports and one hidden variable,
the decision and exact label minimum is \(k\). With uniform factor
\(q\), the simultaneous minima are \(kq\) labels and
\(q(k^2+\binom{k}{2})\) tuples. First-true stars attain both within
the star class even when the competitor can use extra labels. In
the separately scoped helper-free one-hot CNF domain class, the
pairwise layout attains the clause and occurrence minima. The strict
division contract is impossible there for any positive domain.
[Proofs and replay](research/finite_tables/CSP_TO_CNF.md).

## Graph-subset CNF batch

Clique, independent set and vertex cover each have exact SAT and
3SAT adapters with closed source-coordinate size formulas. Their
zero-cap cases now use zero variables and attain simultaneous
N/M/L/width minima. They are smaller on 225 replay profiles and
preserve every source witness count. Shared downstream endpoints give
15 additional exact registered compositions. General active
cardinality optimality and broader route frontiers remain open.
[Proofs and parameters](SUBSET_DUALITY.md#direct-maps-to-sat-and-3sat).

## Graph-mapping batch

The typed incidence scaffold and its smaller factorial-count alternative share
one ordinary graph-mapping witness model for homomorphism, subgraph
isomorphism and induced subgraph isomorphism. The reverse direction uses
typed binary tables. The nine exact primitives support 42 further registered
exact compositions. Six additional direct primitives prove recovery by an
instance-derived positive divisor. The false-format proof gives the simultaneous
minimum pattern and host orders. The factorial variant's active edge
equations have symbolic proofs and independent replay. Alternative layouts
remain an optimality obligation.
[Parameters, proofs and test scope](GRAPH_MAPS.md).

The six registered CSP-to-graph exact adapters use the shared-anchor
layout. Lean proves the emitted adjacency, both witness maps, and the
minimum of all four graph counts in the class with separated variable
and table starts. The typed route compiler uses this same constructor.
[Ordered attachment bound](research/graph_mapping_attachments.md).

The graph-to-CNF batch closes ordinary witnesses, counts and complete
`N/M/L/k` formulas for all 30 direct GM07 variants. The terminal-three
compiler handles compact one-hot domains for both SAT and 3SAT. The binary
compiler combines unsigned bounds, mismatch clauses and functional support
gates. Lean checks both branches of the per-pair selector and its
nondominance on helper, clause and occurrence counts among those formats.
Other per-pair clause templates and whole-route size minima remain open.
[Proof scope](GRAPH_MAPS.md).

The three binary-forbidden GM07 adapters to 3SAT appear in 141 registered
compositions, including 129 exact and 12 count-recovery routes. The first
nine exact compositions now have typed proofs all the way to Subset Sum,
Knapsack and Partition. The remaining compositions share the verified
binary step and have other primitive obligations.

An independent two-block census gives a stronger local comparison class
for the one-hot forbidden-pair adapters. Arbitrary signed clauses without
fresh coordinates correspond to covering forbidden label pairs with
rectangles. The four-cycle example saves eight clauses and 16 literals
with an exact count of four. Lean proves the same local minimum for any
permutation on four labels. [Finite frontier and proof scope](research/graph_map_rectangles/README.md).
