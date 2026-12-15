# Lean verification plan

## Current priorities · 2026-12-15

The [route ledger](K50_CLOSURE.md#typed-compositions-and-computed-minima--december-15)
checks all registered program IDs by counting contract. This includes
the [normalized coloring sources](research/color_tables/NORMALIZED_ROUTES.md).
The [final-stage proofs](research/atlas/basis/README.md) implement the
clause and linear optimizers in Lean and compare their outputs to Python.

The [compact Max Cut compiler](research/atlas/square/README.md) also
checks all branches, including the signed-contact construction, from CNF
through anchored cut witnesses. It supplies stronger results for 49 more
final stages. The [permutation-cover compiler](research/atlas/covers/README.md)
adds 25 more, including the alternating matching criterion and the
spanning thresholds. The [set compiler](research/atlas/sets/README.md)
adds ten comparisons using one implementation for both inclusion orders
and equality. The [six remaining classes](research/atlas/interfaces/README.md)
supply four TSP cost comparisons, three numeric scales, three conflicts,
three color compatibility cases, two capacity arguments and two triple
constraints. Together they cover **390 of 390** final stages.

Next, connect the Python dispatch rules, specialized alternatives and
price functions to the typed maps on arbitrary inputs. The finite
replays check concrete executions. A size proof still depends on its
specified comparison class.

## Numeric-family proof wave (2026-11-14)

LinearPairs/NumericILP share the actual subset-sum and knapsack ILP adapters and
the subset-sum-to-knapsack map. ProjectedILP connects its all-helper affine-row
bound to actual matrices and supplies exact/tagged ordinary codecs and counts.
BooleanWitnessFixtures generalizes typed inverse execution beyond CNF targets.
After this admission, remaining numeric work includes partition conventions
and the positional SAT-to-subset-sum construction; full k=50 closure remains open.
[Exact parameters, scopes and verification](NUMERIC_ILP.md).

The canonical source now also contains the complete retained XOR signed-field
Pareto theorem and general signed-equality exact/division adapters; admission
follows the current formal receipt. [Frontier](PROJECTED_ILP.md), [equality](UNIT_RHS.md).

The next numeric order is: (1) positive first-false partition normalization and
the direct partition-to-subset-sum tail map; (2) the complete subset-sum-to-
partition frontend, including indexed zero choices and the smaller binary-tag
candidate; (3) positional SAT-to-subset-sum digits, exact slack completion and
polynomial declared bit bounds. Shared bounded-sum/noncancellation facts
should support these together. The candidate is not a registered improvement
until its constructor, both ordinary inverses, full parameters and same-source
exact/division controls are verified. Broader instance and whole-grid optima
remain separate from meaningful template-class minima.

## Lean priority: semantic contracts and reason checkers first

Snapshot 2026-10-27. **Start a small formal core now; do not wait for fifty domains, and do not make whole-solver formalization the prerequisite for every experiment.** This prioritizes reusable facts where a single mistake could contaminate the entire grid. The Python code is not yet formally verified.

The [formal project](formal/README.md) now compiles with pinned Lean 4.35.0. It checks witness composition/count preservation, the clausewise prefix bijection and emitted-clause size laws, incidence duality, row-bound reasons, and the raw three-coloring obstruction. [Build/axiom evidence](formal/verification.json). The earlier launcher-only environment has been superseded; no global toolchain setting was changed.

The flattened integer-ID compiler, exact parameter/count/size bounds, finite-cover checker, signed-column substitution and four all-helper gadget lower bounds, the witness-choice exclusion engine, eight fixed-slot exclusions, three positive-count helper lower bounds and an arbitrary-width bit-code bijection are now implemented. The general Python implementation bridge, machine running time, remaining gadgets, arithmetic circuits and native solvers still need proofs. The steps below remain the longer-term plan; their exact completed subset is listed in the formal README.

## First proof slice

1. **Witness relations.** Model an instance family, a witness type and `Valid(instance,witness)`. Keep labels, declared free variables, indexed sets, thresholds, bit encodings and cycle symmetries in the type/specification. A witness bijection is an equivalence between the subtypes of valid witnesses—not just an equality of raw container sizes.
2. **Identity, composition and finite counts.** Prove identity and composition of those equivalences. In mathlib the intended count result is an application of finite-cardinality invariance under equivalence. Parameter transformations compose independently; semantic proofs do not establish time or size bounds.
3. **Functional extension.** Prove that a circuit with full iff gate definitions has exactly one extension of each input assignment. Verify OR/AND/XOR, adders without overflow, prefix comparison and exact-one counters. This supplies the central shared lemma for SAT↔ILP, TSP and exact-cover encodings.
4. **A local gadget pair.** Formalize S01's truth-block/clause-tuple construction and X01's complementary consistency ports. One-per-block and port agreement establish the two inverse laws. The tests already expose the necessary empty/tautological/free-variable cases.
5. **Small reason checkers.** Prioritize the new integer-row lower-bound certificate, then proper-subtour and Hall/coloring certificates. Prove a successful check implies the emitted clause is entailed under the certified module binding. Heuristic discovery and scheduling can remain untrusted.

These steps have more immediate value than proving the behavior of every mutable array, watch list, trail or cache. Later, refine executable implementations against the semantic core, including termination, cache keys, reconstruction and performance bounds where useful.

## What transfer becomes explicit

For an equivalence e:W(A)≃W(B), define `transport(P)(b)=P(e.symm(b))`. Preservation of conjunction, disjunction and implication follows; a disjoint exhaustive branch partition transports to another disjoint exhaustive partition. With finite witness types, each branch count is preserved as well. This gives a reusable correctness theorem for the **semantics** of technique transfer.

For efficient partial-state reasoning, additionally formalize a completion relation C(s,w), a mapping of assumptions/boundaries, and the explanation invariant. A certified deduction must preserve all completions (or record precisely how reconstruction/count factors work). Formality makes missing conditions visible; it does not automatically discover a compact native formula, a cheap incremental representation, a good branch heuristic, or a SAT Competition speedup.

## Reuse existing proof infrastructure

### Palomar SAT foundation and the new counted core

On 2026-10-29 the core gains three semantic contracts, finite product counting/division, exact-one OR/AND/XOR, NAE OR/XOR and shared phase normalization. A reviewed Apache-2.0 SAT semantics/codec from Robert D. Barish's [pinned Cook-Levin project](https://github.com/RBarish-UTokyo/NPCompleteness-Lean4/tree/3e603e795b44fedcf7d6dd65b7d1e30547ead925), registered as [PALOMAR-2026-10-02-000013 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-02-000013&version=1), is imported through a proved decision adapter. See the [review manifest](formal/UPSTREAM_REVIEW.json). Its full machine/Cook-Levin dependency graph is not imported or claimed locally reviewed.

NP-completeness is a classification theorem. It is not a prerequisite for proving a particular transformation's semantics, counting contract or parameter bounds. To prove a target NP-complete, separately supply membership and a polynomial-time reduction from an established hard source. Reuse the upstream foundation for that later bridge; preserve our explicit count and size contracts independently. Its implication-chain SAT-to-3SAT map is not parsimonious: the two-literal source has three models and its five-variable chain has four, with positive fibers 1,1,2.

The adapter keeps `Fin n` counted assignments. The upstream language uses total natural-index assignments only to express satisfiability; those are not a finite counted witness space. Its unary-index codec has no separate declared-n header, while a binary-index variant has its own theorem. The new declared unary-n codec proves witness length polynomial in input size; a machine-based #P claim still requires a polynomial-time verifier. A succinct binary n with arbitrarily many unused variables does not automatically satisfy that requirement. Exact gadget counts and the semantic core remain valid independently of that encoding choice.

The finite-cover checker, canonical signed-column substitution, four all-helper constraint bounds and flattened compiler bridge are now proved. The [obligation ledger](formal/OBLIGATIONS.md) separates these results from machine runtime, helper-count/Pareto bounds and remaining grid refinements. No NP-completeness theorem alone establishes a gadget minimum.

Mathlib already provides an [LRAT-to-Lean-kernel path](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Sat/FromLRAT.html). Study that boundary before designing a new propositional checker. LRAT establishes propositional UNSAT consequences; witness bijection, exact #P semantics and the correctness of an external arithmetic/global reason still require their own arguments or a verified certificate translation. SAT models also need checking.

The practical architecture is an untrusted fast heuristic proposing a small certificate, a proved checker accepting valid reasons, and the existing SAT proof machinery consuming their Boolean consequences. This lets experiments advance while keeping the trusted boundary small. Lean and benchmark development should proceed alongside each other; neither replaces the other.

Generic uniform composition, private-block decision/exact/uniform gluing, a single shared phase, additive layout lower bounds and OR4 helper-coordinate optimality are now checked. The [post-K=50 family-hub plan](HUBS.md) consumes these proof interfaces; complete isolated OR4 size minima are now checked using reusable clause-cube and unit-elimination bridges. The OR5 actual-clause signature bridge and four-clause minimum are now checked. The symbolic four-binary exclusion now closes the full isolated OR5 size optimum. The retained-port OR4 decision vector is now fully checked using reusable minimal-core/autarky and signed-slot proofs, plus a verified finite deletion minimizer. Every at-most-three-clause minimal zero-core has at most two active helpers. Monotone equal-fiber and two-core full-capacity proofs now close the all-helper uniform four-clause minimum. Private-unit fiber reconstruction, exact parameter partitions, core capacity and weighted omitted costs now close the full retained-port exact/strict size minima, with ordinary witness maps. Concrete private CNF allocation and independent OR4 compiler optimality are now closed in PrivateLayout/OR4Compiler, including exact parameter sums and one global division bit. Guarded isolated/recursive and graph/arithmetic adapters remain open. See [compiler proof and scope](research/or4_compiler_layout.md).


The canonical Hamiltonian position-matrix family is now closed in the typed core: both graph directions to SAT/3-CNF, root/orientation/minimum-size rules, all ordinary-target witness inverses, counts and full parameter formulas. New reusable permutation, variable-reindexing and weighted-clause accounting interfaces support further graph/CSP proofs. Next are reversal/rotation multiplicities and forced-path contraction, followed by the port-gadget layouts. [Proof scope](research/hamiltonian_matrix_proof.md). No Hamiltonian size optimum or whole-grid upgrade is inferred.


The [Hamiltonian symmetry follow-up](research/hamiltonian_symmetry_proof.md) now proves structural rotation/reversal/dihedral tags, typed count recovery and exact SAT/3-CNF sizes for noncanonical matrices, plus H04D's native factor-two map and doubled edge counts. Its n-vertex coordinate is optimal only under explicit injective source-vertex retention; edge/unrestricted optimality is not asserted. The seven uniform-count variants are now admitted with whitelisted source factors and explicit runtime reconstruction tags. H02 forced-path contraction and both ordinary witness inverses are now proved. The exact three-vertex path attains the simultaneous vertex/edge minimum (3n,2n+m) in the uniform simple port-template class. Generic unordered-edge accounting and the complete H02 parameter vector are proved. Port-gadget refinement and unrestricted optimality remain open. [Proof and scope](research/hamiltonian_split_proof.md).


## Hamiltonian/TSP cost closure (2026-11-04)

Generic positive unsigned-width minimality and weighted-sum shift, below-minimum and tight-support laws are proved. Both H05Z zero/one and H05 positive metric ordinary-tour bijections, counts and complete parameters are proved. H05Z attains the complete unsigned-format payload minimum under injective source-vertex retention; H05 has a separate positive-alphabet bound assuming nominal cost capacity at least two and budget at least target order. This is not optimality over all metric encodings or arbitrary reductions. The existing native tight-support branch has a proved semantic witness equivalence; mutable implementation and performance remain open. [Complete statement and independent boundary evidence](HAMILTONIAN_COSTS.md).


## Graph-subset dualities (2026-11-04)

All six direct clique/independent-set/vertex-cover maps now have arbitrary-size ordinary Boolean-subset bijections, finite count equality and full destination vectors for every signed threshold. Shared graph-complement cardinality, positive signed/common-field width minima and subtraction bit growth are proved. Retained-vertex/same-threshold format minima are separate from the stronger fixed-codec theorem: a graph independent of k, fixed labels/converter/bound map and pointwise correctness for all signed k force every offdiagonal adjacency bit. This proves matching edge counts and minimum fields in that class. Candidate witness inverses and factor-one uniqueness on positive instances are proved. Aggregate counts, a restrictive single threshold, alternate codecs, extra vertices and decision-only existence equivalence do not satisfy that class. [Statement, boundaries and limits](SUBSET_DUALITY.md). Subset ILP closure is recorded below; arithmetic CNF and native mutable-state refinements remain open.


## Direct subset-to-ILP closure (2026-11-04)

All three base subset-to-ILP maps now have actual integer-matrix semantics, both ordinary witness inverses, exact counts and complete piecewise destination vectors in Lean. Shared signed sums, field folds, unordered constraints and empty/singleton resolution close the compact and literal-reference forms. Proved impossible/unique cases use globally minimal false/true target formats; vacuous cardinality rows are removed. The compact identity-row base is simultaneously no larger than its literal reference in variables, rows, nonzeros, both signed widths and dense payload. General row minima, alternate Boolean codecs, sparse formats, arithmetic CNF and native solver refinement remain open. [Statements, exact formulas and tests](SUBSET_ILP.md). These component results do not close whole-grid optimality.


## Boolean ILP polarity and field-frontier closure (2026-11-04)

All six registered V03/V03U maps now have ordinary witness/count proofs and complete destination vectors under Boolean variable complementation. Shared proofs cover arbitrary masks and signed ILPs, exact fields from conflict-shape statistics, a one-bit RHS/graph-witness equivalence, matching conditional fixed-row minima, the complete cardinality-only field frontier and its dense-payload minimum. The actual default never increases reference dense payload; the unit mode has both fields at most two bits for every source. The prefix choice can miss an existing better mask, retained as a positive control. Other matrices/codecs, strict-factor minima, sparse formats, machine runtime and full-grid closure remain open. [Proofs, cases and exact formulas](SUBSET_POLARITY.md).


## Checked mask and dense-format follow-up (2026-11-05)

The actual six subset-to-ILP adapters now use two checked polynomial greedy proposals. Ordinary witness/count maps, full actual-mask vectors and dominance over the prefix are proved for every proposal. Accepted one-bit masks attain fixed-row optima. Matching independent-set/clique-partition certificates have a Boolean checker equivalence, exact size spectra and constructive conditional mask optima; a positive 13-vertex greedy failure remains explicit. [Checked masks](CHECKED_MASKS.md).

Isolated OR counts give arbitrary-matrix dense Boolean ILP N/M/field/payload minima: exact (k,1,1,1,k+1), strict division (k+1,1,1,1,k+2), k>=2. Both ordinary witness codecs attain them. The actual edgeless-independent-set/threshold-one frontend has an all-n count bridge and attains exact coordinates at n>=2. Decision elimination has a separate constant-format minimum. NNZ, other graph regimes, sparse formats, machine runtime and full-grid closure remain open. [Bounds and proof](ILP_COUNT_BOUNDS.md). Shared arithmetic-CNF and remaining family semantic adapters take priority after this batch.

## Clausal ILP frontend closure (2026-11-05)

Signed normalization, complete single-clause recognition and ordinary competing-clause occurrence minima are compiled in the shared Lean library. The checked all-clausal/individually-impossible frontend has raw and prefix-3-CNF witness/count/parameter proofs. [Full scope](ILP_CNF.md). The concrete arithmetic fallback and complete mixed layout are now proved; machine runtime remains open.

## Joint arithmetic-cell closure (2026-11-05)

`WitnessCover` and `BoundedCatalogue` now connect complete counted template searches to arbitrary raw signed/repeated clauses, weighted occurrence budgets and kernel-checked lower bounds. `FullAdderCell` proves the actual ten-clause emitter for arbitrary signed/aliased inputs, both ordinary witness inverses, exact counts, strict free-tag recovery and exact parameters. `FullAdderBounds` proves minimum-variable Pareto points (6,10,30) for decision/exact and (7,10,30) for strict division in the retained five-port width-three template class. Clause/occurrence minima apply at those minimum variable counts; larger helper counts remain a separate search.

The shared Python default uses three helpers/ten clauses/thirty occurrences per cell, with all size predictors updated. The native half adder uses two/six/sixteen, with retained-port minimum-variable Pareto points (4,6,16) exact/decision and (5,6,16) strict proved in `HalfAdderBounds`. `FunctionalBlocks` now proves arbitrary framing, heterogeneous concatenation, source preservation, final assertions, ordinary witness inverses, exact/tagged counts and additive parameters. Strict references are dominated and are not registered. Concrete joint-word wiring, constant comparison and modular sum/comparison now have universal ordinary witness/count/parameter proofs. A proved cached-vector interpreter executes the same encoder without recomputing prior cells. Integer sum comparison requires no overflow. Repeated weighted sums and mixed-row wiring are now closed; next compare constant first-carry and discarded final-carry specializations before claiming word optimality. The separately checked five-gate reference remains historical design context, not the production word adapter. [Exact statements and evidence](ARITHMETIC_CIRCUITS.md).

## Complete mixed-ILP proof layer (2026-11-05)

The full signed ILP-to-SAT constructor now has universal Lean proofs for both clause-recognizing and arithmetic policies, raw/prefix-three modes, ordinary exact witness inverses and one global factor-two reference. Repeated weighted sums establish integer meaning from the chosen no-overflow capacity. Guarded concatenation preserves actual assertion/gate order; the hybrid compiler allocates a shared false bit exactly when needed. Full N/M/L polynomials and the exact raw maximum width include vacuous/false/free-variable branches. The actual default N/M/L and binary ID width are no larger than the arithmetic reference for every input; raw long-clause width is a separate tradeoff. These are constructor comparisons, not unrestricted optima.

The new implementation evidence distinguishes 2,820 complete tiny-target profiles, 1,676 complete-native-model-set profiles with sampled invalid worlds, and 24 cost-only profiles: 565 cases / 4,520 profiles, 41,728 source worlds, 493,859 target worlds, 35,316 ordinary inverse/model checks and 28 corruption guards. The exact and strict forms share each source case; 1,856 positive pairs show the strict count doubles, and 392 pairs remain zero. Huge ID headers are never assignment-enumerated. Exact dominates the strict free-bit reference, so no dominated primitive is registered. See the ILP/CNF guide for formulas and source links. Machine runtime, contextual word optimization, remaining family adapters and the whole k=50 closure remain open.

## All-helper projected clause-width closure (2026-11-14)

The retained half/full-adder and AND/OR/XOR relations now have a matching maximum-clause-width minimum of three for every coordinate-projected representation, with no helper-count bound. Exact positive and arbitrary positive-uniform fibers inherit the decision obstruction; actual pure and factor-two constructions attain the width bound. Complete-world prefix/wanted codec laws connect the existing adder catalogue contracts for all helper counts and positive requirements. Generic actual fiber enumeration, padding and coordinate reindexing supply reusable typed inverse/count transport. This proves the width coordinate in that class, not larger-helper M/L frontiers, nonlocal codecs, alias/constant-context minima or unrestricted transformation optima.

The canonical implementation checks execute both typed inverse maps in 14 complete cell profiles and 6,200 transport profiles over all 522 tiny normalized CNFs, including empty/false/free/aliased-boundary cases. There are 3,985 codec checks, with wide samples explicitly separated from complete small cases, and 45 corruption guards. See the projected-width guide for the exact scopes, source files and counts. The standard majority-closure argument carries no new mathematical novelty claim. Full k=50 proof closure remains open.

[Projected-width proof and evidence](PROJECTED_WIDTH.md).
## Seeded arithmetic library checkpoint (2026-11-14)

The first-term seeded word/row library now proves modular arithmetic, integer semantics with capacity, exact and factor-two ordinary witness maps, costs and the precise saving over the old accumulator. Its Python implementation is independently checked. Next promote it into the existing complete ILP compiler, proving the unary width-two case and aggregate parameter/reference comparisons before replacing the old path. [Proof and scope](SEEDED_ARITHMETIC.md).



## Sum-only parity and helper-slice closure (2026-11-14)

The four-distinct-port width-three parity cell now has ordinary-CNF minimum-variable Pareto proofs: decision/exact (5,8,24), strict uniform (6,8,24) with forced factor two. At the one-helper minimum, every decision representation is automatically exact. Generic raw helper restriction, ordinary boundary/fiber bijections and the isolated-model clause bound are reusable. The signed/aliased native two-XOR sum-only program has both inverse/count/size proofs and exact canonical row correspondence. Larger-helper M/L tradeoffs, width-four or alternate decoders, contextual alias optima, complete endpoint word wiring and full k=50 closure remain open. The existing full word/ILP layout has not been replaced.

[Exact proof scope, parameters, prior art and independent boundary tests](PARITY_SUM.md).


## Parameterized endpoint word and row proofs (2026-11-14)

The signed/aliased modular word constructor now has all-width semantics, ordinary exact/tagged witness/count maps, raw/framed N/M/L formulas and proved endpoint savings against the retained full-cell loop. A backend interface shares seeded accumulation and comparison proofs across both constructors; the reference instantiation equals the existing seeded emitter literally. The explicit modular Python word/row helper is independently checked. The registered default ILP constructor now uses the modular seeded accumulator. Shared mixed/hybrid frontend proofs, grouped costs, default low-width admission and reference dominance are complete. Larger-helper/context tradeoffs and whole-word/global optimality remain open. See [MODULAR_ILP.md](MODULAR_ILP.md).

[Exact scope, vectors and implementation evidence](WORD_ARITHMETIC.md).


2026-11-14 integration: [modular ILP backend and exact grouped vectors](MODULAR_ILP.md) are now shared across reference/default constructors. The canonical two-bit modular-addition proof establishes the retained width-three private-variable minimum, with M/L, strict-factor minima and broader optima still open. RR020/RR021 record novelty as unestablished.


2026-11-14 partition integration: six canonical shared modules prove the actual
packed partition-to-Subset Sum map, both ordinary inverses, normalized/raw count
conventions, full vectors, polynomial payload and coordinatewise reference
dominance. Generic Subset Sum normalization has minimum actual unsigned fields
and certified target>total false-format minima, preserving zero-weight free
choices. [Proof scope and all-world implementation checks](SUM_NORMALIZATION.md).
The forward binary-tag constructor, remaining numeric adapters, machine runtime
and whole k=50 optimality/formal closure remain open.
