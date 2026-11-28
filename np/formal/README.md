# Numeric-family bridge proofs

The [partition and Subset Sum normalizer](../SUM_NORMALIZATION.md) adds ordinary
inverse/count proofs, complement phase conventions, complete actual output
vectors, minimum unsigned fields, certified false format minima and reference
dominance. Six reusable modules serve the registered packed partition map.
The forward binary-tag portfolio and fixed positive-target frontier are now in the canonical source and explicit audit; admission follows the current receipt. The registered forward constructor now uses the proved shared policy with the direct 14-bit fixed block; the older ternary emitter is an explicit unregistered reference. See [PARTITION_FORWARD.md](../PARTITION_FORWARD.md).

The existing subset-sum/knapsack-to-ILP maps and subset-sum-to-knapsack map now
have shared ordinary witness/count/field proofs, with declared unsigned source
widths and polynomial signed-output payload bounds. The actual-matrix XOR row
minimum covers every private dimension under retained-coordinate projection;
strict counts have explicit factor and inverse maps. See
[NUMERIC_ILP.md](../NUMERIC_ILP.md) for exact scope and finite implementation checks.

## Checked Lean core

The [clausal ILP frontend](../ILP_CNF.md) adds shared signed normalization, complete single-clause recognition and occurrence bounds, ordinary raw/prefix witness maps and exact parameters for all-clausal or individually impossible inputs. The complete mixed arithmetic backend now has universal ordinary exact/tagged witness maps, exact full-instance parameters and actual-constructor reference dominance; see the new mixed-ILP section below. Current declaration counts, pointwise comparisons and source hashes are in [verification.json](verification.json).

Run from this directory:

```powershell
python verify.py
```

Pinned toolchain: **Lean 4.35.0**. No Mathlib download or global toolchain changes are required. The project uses Lean's standard library. `verification.json` records the actual build, theorem axioms, source hashes and cross-language checks. The verifier builds dependencies serially under a 2 GB process-tree cap, including on a clean checkout.

## What has been proved

| Module | Checked content |
|---|---|
| [Witness](NPFormal/Witness.lean) | Explicit valid-witness bijections; identity, inverse and composition; unique fibers; decision preservation; predicate/deduction and disjoint exhaustive branch transport. |
| [Counting](NPFormal/Counting.lean) | A bijection gives equal lengths for any complete, duplicate-free finite witness enumerations. This is a general theorem, not an assertion based on finite experiments. |
| [Prefix](NPFormal/Prefix.lean) | Full-iff OR clauses, deterministic R02P-style prefix extension, uniqueness for arbitrary width, exactly max(width−3,0) auxiliaries. |
| [Emitted](NPFormal/Emitted.lean) | The truth-valued emitted clauses have the prefix semantics, width at most three, exactly 1+3S clauses and w+6S literal occurrences for S=max(w−3,0). |
| [SAT relation](NPFormal/Sat3.lean) | Formula-wide witness bijection for the clausewise prefix encoding, with explicit declared original variables and indexed clause auxiliary vectors. Empty clauses, no clauses, repeats, tautologies and free variables stay in the statement. |
| [Set duality](NPFormal/SetDuality.lean) | Set cover↔hitting set by incidence transpose, in both directions; signed bounds and indexed empty/equal rows retained. |
| [Integer reasons](NPFormal/LinearReason.lean) | A row minimum bounds every completion extending the assumptions. A checked minimum above the RHS therefore excludes all such completions. |
| [Color obstruction](NPFormal/ColorObstruction.lean) | No raw labeled three-coloring space is bijective with Bool, including empty vertex types. Models of the explicit XOR CNF have a Bool bijection; hence even that SAT formula has no parsimonious raw three-coloring target. |
| [Count contracts](NPFormal/CountContracts.lean) | Decision and positive uniform-factor reductions, exact finite product enumeration, general count multiplication and division recovery; factor one gives a pure witness bijection. No machine cost is inferred. |
| [Boolean gadgets](NPFormal/BooleanGadgets.lean) | Functional exact-one OR/AND/XOR and terminal forcing; anchored and relative NAE OR/XOR; phase involution, normalization equivalence and one shared factor of two, with exact division. The phase theorem requires the stated normalization equivalence for the whole instance. |
| [Palomar adapter](NPFormal/PalomarBridge.lean) | Our typed declared-variable CNF has the same decision semantics as the reviewed upstream SAT semantics/codec; clause-width bounds are preserved. Counted witnesses remain finite declared assignments. |

The current proof wave adds the [flattened compiler](NPFormal/FlatCompiler.lean), [exact parameter bounds](NPFormal/CompilerBounds.lean), [declared codec and polynomial size](NPFormal/EncodingBounds.lean), [concrete finite model counting](NPFormal/FiniteModels.lean), [cover checker](NPFormal/CoverChecker.lean), [signed substitution](NPFormal/GadgetSubstitution.lean), [canonical columns](NPFormal/CanonicalColumns.lean), [catalogue reflection](NPFormal/TemplateBridge.lean), and [four all-helper bounds](NPFormal/GlobalExamples.lean). The complete closed/open ledger is [OBLIGATIONS.md](OBLIGATIONS.md).

The axiom audit checks 2067 declarations. Only Lean's usual `propext`, `Classical.choice` and `Quot.sound` are permitted. The verifier rejects proof holes, added axioms, unsafe declarations and native-decision escapes in all compiled local sources. Computation proofs use the Lean kernel. The generated NAE reflection modules are split to keep clean builds below the memory cap.

## SAT, counting and optimality scope

`FlatCompiler.reduction` now proves a bijection for the actual fresh integer-ID output. `FlatCompiler.output_parameters` proves N=n+S, M=m+3S, L'=L+6S, width at most three and IDs in range. `FiniteModels.compiled_count` proves exact #SAT equality for all typed input formulas. `EncodingBounds` adds an injective declared-n codec, a witness-length bound and polynomial serialized output size. A Turing-machine running-time adapter remains open.

The cover checker is proved sound and complete for its finite templates. Exhaustive signed-triple reflection and canonical-column substitution turn four concrete certificates into lower bounds of 3, 3, 3 and 8 constraints for exact-one OR/XOR and anchored NAE OR/XOR, over any helper count. These theorems are scoped to the stated gadget templates. They do not prove helper-count Pareto optimality or whole-grid optimality.

The verifier compares Lean and Python on 8,228,034 valuation comparisons: 10,927 original/auxiliary prefix valuations, 2,066 assignments of 522 complete small CNF formulas, 272 Boolean-gadget valuations, and 24,956 source/target valuations of 1,373 flattened compiler formulas. The new family exhausts signed clauses through width five over two variables, then includes long multi-clause instances, empty formulas/clauses, unused variables and all eight 3-SAT clauses. The new representation wave adds 526 bit-code comparisons (including 128-bit boundaries) and 6,656 complete catalogue predicate/world comparisons. A separate 2,048-scenario audit compares the generic witness-choice checker with exhaustive formula-subset enumeration, including empty/duplicate world inventories, zero lower bounds and exact/uniform capacities. All target assignments are enumerated to detect extra models. This is finite evidence for Python refinement, not a proof of the Python interpreter.

## Reusable helper-count proof engine

[RepresentationChecker](NPFormal/RepresentationChecker.lean) proves saturation monotonicity, exhaustive fixed-size witness selection, obstruction pruning and the soundness of the recursive whole-template exclusion checker. Its interface is a finite predicate table, so the proof engine has no SAT-specific syntax. Decision, exact and uniform counts use one lower/optional-upper fiber contract.

[CatalogueBridge](NPFormal/CatalogueBridge.lean) proves that every actual signed triple formula is represented by the complete semantic catalogue, with tautologies handled explicitly. Eight [fixed-slot exclusions](NPFormal/RepresentationExamples.lean) share five catalogue proofs and split the larger searches into checked prefix lemmas to respect the memory cap. [RepresentationBounds](NPFormal/RepresentationBounds.lean) derives three lower bounds for every positive per-boundary count requirement: exact-one OR/XOR need at least three helper bits; anchored NAE XOR needs two ordinary helpers plus the retained reference. Strict-division helper minima and the remaining Pareto proofs remain open.

[BitCodes](NPFormal/BitCodes.lean) proves a bijection between n Boolean bits and Fin(2^n) for every n, including zero. The counting convention used by the finite tables retains every declared bit. [Obligation ledger](OBLIGATIONS.md), [K=50 closure program](../K50_CLOSURE.md).

## Composition and independent layouts

[Composition](NPFormal/Composition.lean) supplies product/association and explicit mixed-radix witness maps, pure-to-uniform conversion, and `UniformReduction.trans`. Its factor is f.factor(i)*g.factor(f.map(i)); the second factor is evaluated at the actual intermediate instance.

[PrivateBlocks](NPFormal/PrivateBlocks.lean) gives complete dependent-product enumerations, structural tag coding, decision/exact/uniform gluing, product counts and division recovery. It keeps retained constraints explicit and requires sound source projection; a target cannot be made correct by silently adding the desired source predicate. Empty block families have one empty private tuple and factor one. A separately supplied global phase is counted once, with factor two after the private product.

[LayoutCosts](NPFormal/LayoutCosts.lean) proves aggregation of componentwise additive lower bounds and matching simultaneous attainment. Shared overhead is charged once. Concrete layout decomposition and nonadditive parameter formulas remain separate hypotheses.

[WidthObstruction](NPFormal/WidthObstruction.lean) proves a generic OR width obstruction and excludes full-capacity positive fibers for every helper count. [OR4Bounds](NPFormal/OR4Bounds.lean) proves the one-helper lower bound for positive uniform counts, the two-helper lower bound for strict division, and matching exact/uniform-two constructions with explicit output parameters. All-helper clause/occurrence lower bounds and complete decision/exact/strict size minima are now closed below, with actual typed witness maps.

The new implementation comparisons cover 1,555 mixed-radix tags; 85 product-domain profiles including zero factors (259 tuples); all 11,310 tiny private-block valuations; 1,554 shared-phase tags; 1,893 raw narrow CNFs (15,144 valuations); 128 OR4 valuations; 15 pure-gluing source witnesses; and 140 route witnesses at five source instances, including an empty source. Together with the earlier fixtures, there are 8,228,034 valuation comparisons. The separate representation checker retains its 2,048 exhaustive scenarios. This evidence does not formally refine the Python route executor.

## GitHub reuse and review

[UPSTREAM_REVIEW.json](UPSTREAM_REVIEW.json) pins the repository, commit, files, review scopes, licenses and semantic differences. The first adopted upstream argument is Pierre Senellart's [prefix valuation](https://github.com/PierreSenellart/descriptive-complexity/blob/fc068f65d3c07d48539238f54afccd7c5da240fc/DescriptiveComplexity/OccurrencePrefix.lean), under Apache-2.0. Its complete 140-line source was reviewed; the local executable-list adaptation is compiled independently. [License](licenses/Apache-2.0.txt), [notice](NOTICE), and [unmodified review reference](references/OccurrencePrefix.lean) are retained.

Two mismatches prevented blindly importing broader claims: upstream SAT counting fixes unused domain elements false, and its clique counting uses exactly-threshold witnesses. Our contracts keep declared free variables and all qualifying ≥k subsets. The large first-order compiler was inspected only in relevant sections and is not imported or claimed fully audited. The other repository candidates supplied research leads only; code without a verified license was not copied.

## Next formal steps

The remaining obligations are machine running time, concrete primitive/layout adapters, remaining clause/occurrence and Pareto bounds, and native solver/technique-transfer refinement. Generic private-block and uniform-composition laws are now closed. Keep these separate from the completed witness, counting, parameter and four constraint-lower-bound proofs. See [OBLIGATIONS.md](OBLIGATIONS.md).

## Palomar reuse and proof layers

The second adoption is the complete, reviewed 398-line [SAT module](vendor/palomar/Complexity/SAT.lean) from Robert D. Barish's [NPCompleteness-Lean4](https://github.com/RBarish-UTokyo/NPCompleteness-Lean4/tree/3e603e795b44fedcf7d6dd65b7d1e30547ead925), pinned by [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-02-000013&version=1). Its exact [license](licenses/NPCompleteness-Lean4-Apache-2.0.txt), registry record and source hashes are retained. The unmodified module imports Init and compiles with our stable 4.35.0 toolchain; upstream used 4.35.0-rc2. No toolchain or Mathlib migration is needed.

The upstream Cook-Levin/NP-completeness proofs are a candidate complexity foundation, not an imported dependency. Its statement file contains intentional statement placeholders; that file is never imported. Classification, polynomial-time implementation, witness counting and optimality are separate obligations. The local decision adapter does not claim a bijection with all total Nat assignments, and the upstream chain compiler cannot replace the pure map: a two-literal source has three witnesses while that chain has four, with positive fibers 1,1,2.

The elementary unary size recurrences in `EncodingBounds` adapt the fully reviewed upstream `SATBounds` module; its unmodified reference and Apache-2.0 attribution are retained. The new declared header and fresh-prefix bounds are local. Full upstream NP-completeness is still separate from the completed semantic and size proofs.

## Isolated component recoding

[IsolatedOR4](NPFormal/IsolatedOR4.lean) proves the explicit fifteen-model code/vector bijection, actual OR4 and target CNF semantics, both model counts, the unused-bit q=2 equivalence and the finite two-clause width/overlap arithmetic exclusion. [Composition](NPFormal/Composition.lean) adds reusable predicate restriction. RecodingFixtures exhausts 112 source, target and strict-tag valuations plus 44 arithmetic signatures, compared independently with Python. The complete isolated OR4 simultaneous minima are now Lean proved; its experimental whole-instance compiler layout remains a separate refinement obligation. This does not replace shared-port gadgets. [Research ledger](../RESEARCH_RESULTS.md).

## Unrestricted variable minima and reusable count spectra

[CountCubes](NPFormal/CountCubes.lean) proves arbitrary partial-assignment counts, complement counts and three-predicate inclusion-exclusion. [CNFDensity](NPFormal/CNFDensity.lean) proves that a nonconstant width-k CNF rejects at least 2^(n-k) assignments. It covers arbitrary formula sizes, signs, repetitions, tautologies, free variables and empty rows. Consequently exact OR4/OR5 recodings need at least five/six target variables; strict uniform recodings need at least six/seven for every integer factor greater than one.

[IsolatedOR5](NPFormal/IsolatedOR5.lean) proves the actual typed six/seven-variable targets, counts 31/62, clause/occurrence parameters, witness/vector bijection and matching variable-coordinate optima. [OR5ClauseBound](NPFormal/OR5ClauseBound.lean) and sixteen small kernel proof shards exclude positive multiples of 31 in the complete three-clause support-signature superset and prove arbitrary unused-bit lifting. The actual-CNF semantic map and unrestricted four-clause minimum are now Lean proved. The final four-binary exclusion is now proved symbolically through prime-divisor component products and a four-support cut theorem. The full simultaneous OR5 exact/strict minima are closed. The whole experimental compiler layout is tested, not formally refined.

OptimalityFixtures adds 1,555 partial-assignment valuations across 121 profiles, 224 OR5 codec/strict valuations, 474 complete small-CNF count comparisons and 1,672 signature comparisons. Total Boolean valuation comparisons are 2,619,836; count/signature comparisons are reported separately. Source hashes and audit entries distinguish these checked theorems from full-grid optimality.

## General OR-k induction, support bounds and counted reversal

[ORFamilyBounds](NPFormal/ORFamilyBounds.lean) proves unrestricted exact/strict N lower bounds for every k>=4. [ORFamily](NPFormal/ORFamily.lean) proves all-k source ranks/counts, the even-arity mixed-radix witness induction and the doubling cost recurrence. [SupportCompression](NPFormal/SupportCompression.lean) gives used/free coordinate and model bijections, a full power-of-two count law, and general L>=k+1 and 3M>=k+1 bounds. [IsolatedOR6](NPFormal/IsolatedOR6.lean) closes the complete simultaneous exact (7,3,7) and strict-division (8,3,7) minima over arbitrary width-three targets. These isolated codecs do not preserve shared boundary ports.

[CountedProjection](NPFormal/CountedProjection.lean) proves arbitrary dependent completion-tag reconstruction, constant-factor/exact specializations and weighted counts. ORFamilyFixtures adds 523 source, 341 even-step, 448 OR6, 7,512 projection and 1,365 support-partition valuations; 11 cost and 1,023 projection profiles are separate. The concrete recursive CNF layout and semantic-gadget-recognizer frontend remain implementation-refinement obligations. Universal attainment of the variable bound and full-grid optimality are open.

## All-arity construction recurrence

[ORRecurrence](NPFormal/ORRecurrence.lean) proves the even/odd size recurrence, exact variable identity, forest cost identity, positive-arity binary-digit coverage and floor-logarithmic depth power interval. [ModelSuccessor](NPFormal/ModelSuccessor.lean) proves the 2m+1 branch bijection/count law, actual emitted selector-CNF semantics and N/M/L increments, preservation of binary clauses, and the complete ordinary-CNF witness equivalence. Generic disjoint-union enumeration is reusable across families.

RecurrenceFixtures adds 511 cost cases, 142 isolated-corner profiles with 2,104 raw valuations and 60 actual-CNF valuations, independently compared with Python. The remaining formal boundary is the complete recursive assembly/rank implementation and isolation reason checker; the typed successor frontend is closed. [Derivation and test scope](../OR_RECURRENCE.md). Universal optimal attainment remains open.

## CNF semantic bridge and complete isolated OR4 minima (2026-11-04)

[CNFCubes](NPFormal/CNFCubes.lean) proves that each actual signed clause rejects either no assignments or a partial-assignment cube, exact two-clause inclusion-exclusion and support-union bounds. Repeated literals, tautologies, empty clauses and arbitrary unused declared variables are included. [UnitElimination](NPFormal/UnitElimination.lean) proves the actual residual CNF semantics, witness/tag bijection, factor-two count when the eliminated bit remains declared, width preservation and strict occurrence decrease for a present unit. These reusable results apply to arbitrary formulas; no untrusted normalization oracle is assumed.

[OR4Optimality](NPFormal/OR4Optimality.lean) connects these semantic theorems to a small kernel-checked arithmetic superset. Every width-three CNF with 15q models for a positive integer q has at least five variables, three clauses and six literal occurrences. For q>1 at least six variables are necessary. The ordinary typed targets and both witness inverse maps attain (5,3,6) exactly and (6,3,6) with factor two. Decision-only elimination to the empty zero-variable target is separately proved correct and changes the count to one. The existing research result is formally closed within this isolated-component class; guarded allocation, shared-port optimality and whole-grid optimality remain separate.

CNFCubeFixtures adds 360 raw clauses (2,443 valuations), 820 normalized ordered clause-pair counts, 2,088 unit-elimination profiles (8,416 valuations), and 96 exact/strict target valuations. There are 239 positive unit profiles with strict count increase and 1,849 contradictory profiles with zero in both domains. Every valid residual witness and each tag is compared independently with Python; missing/duplicate profiles and incomplete assignment enumerations are rejected. Boundaries include all eight full-width three-variable clauses, opposite units, repeated literals, tautologies, no residual clauses and unused bits. The total is 2,619,836 Boolean valuation comparisons; count-only profiles are reported separately.

## OR5 semantic closure and shared free-bit contracts (2026-11-04)

[FiniteRegions](NPFormal/FiniteRegions.lean) proves support/Venn identities and bounds for arbitrary predicate lists. [ClauseCompatibility](NPFormal/ClauseCompatibility.lean) proves a quadratic-in-width syntactic consistency test, a concrete falsifier, tautology removal with all declared free bits retained, and the pairwise consistency theorem for triple intersections. [ClauseSignatures](NPFormal/ClauseSignatures.lean) maps actual signed clauses to their exact integer count profile; [SupportCompression](NPFormal/SupportCompression.lean) now proves that every compressed declared coordinate occurs. These are semantic theorems, not assumptions about an external normalizer or truth table.

[OR5Optimality](NPFormal/OR5Optimality.lean) closes the four-clause minimum for every arbitrary width-three target CNF with 31q models and q positive, including tautologies, repeated literals/rows and unused variables. The existing exact/strict constructions attain this minimum. A generic clause-to-occurrence theorem in UnitElimination gives L>=8; a present unit strengthens it to nine. The four-binary exclusion is now closed by the symbolic component proof below, completing the attained L=9 minimum. Both ordinary typed OR5 witness maps are now connected to the shared [CNFFreeBit](NPFormal/CNFFreeBit.lean) bijection and factor-two law, which OR4 also reuses.

SignatureFixtures checks 61,613 actual triple profiles (61,429 distinct), including all 51,735 normalized three-clause multisets through four variables, 9,261 raw ordered two-variable triples, raw repeated/tautological diagonals, deterministic nine-variable samples and the maximum disjoint support. It also checks 360 syntactic-coherence/counterassignment cases, all 522 tiny free-bit formula profiles (4,132 complete target valuations), and 160 ordinary OR5 exact/strict witness valuations. Counts are recomputed independently from assignment masks; every free-bit tag and inverse is checked. These add 4,292 Boolean valuation comparisons; count-only profiles are reported separately. This remains partial coverage of the k=50 implementation proof obligations.

## Symbolic four-binary exclusion and complete OR5 minima (2026-11-04)

[CNFDisjoint](NPFormal/CNFDisjoint.lean) proves actual model-product maps and both inverse laws for an explicit disjoint coordinate partition, including declared free bits. [CNFComponentBounds](NPFormal/CNFComponentBounds.lean) supplies a certified prime-modulus interface: a positive prime-divisible count cannot split into two components each below the proved clause minimum. A 31-residue certificate is kernel checked. [FourSetCuts](NPFormal/FourSetCuts.lean) uses sixteen Boolean membership states and a symbolic repetition budget to show that four supports of size at most two, with union at least six, have a nontrivial disjoint cut. Its small identities are lifted to arbitrary finite lists by reusable summation lemmas.

[FourBinaryClauses](NPFormal/FourBinaryClauses.lean) combines these results with the previously proved four-clause minimum. OR5Optimality discharges that premise with its own theorem and closes the full exact (6,4,9) and strict-division (7,4,9) simultaneous minima, including every positive count multiplier. A generic tight-row/unit-elimination theorem closes the last occurrence step. The decision-only (0,0,0) component target is separately proved correct. [Full mathematical argument and scope](../research/or5_symbolic_proof.md).

ComponentFixtures adds 24,710 split profiles with 197,232 full assignment/witness-product comparisons; 1,863 partition-guard cases; 48,683 support-cut profiles; and 96 prime-residue checks. Cases retain a composite-modulus product 15=5*3, where neither factor is divisible by 15, and a connected four-edge path on five variables, where the six-variable support premise fails. These guard the new theorem's critical preconditions. Counts and both inverse maps are checked independently. The current total is 2,619,836 Boolean valuation comparisons; the profile/count-only checks are separate. The earlier large Python four-binary replay remains independent evidence. The full k=50 implementation and runtime obligations remain open.

## Minimal cores and retained-port decision optimum (2026-11-04)

[MinimalCores](NPFormal/MinimalCores.lean) proves constraint-independent minimal-core extraction, monotonic satisfaction, autarky extension/exclusion, occurrence-aware deletions and the bridge from single-deletion to full sublist minimality. [FiniteCores](NPFormal/FiniteCores.lean) proves a complete-world checker and actual deletion minimizer; the result is inclusion minimal, not minimum cardinality. The empty-world and inventory-completeness conditions are explicit.

[RetainedCores](NPFormal/RetainedCores.lean) proves positive essential-port coverage, absence of negative ports in minimal zero-cores, both signs of every active private variable, and the general signed-slot budget n+2H<=L<=kM. It proves H>=1 when k<n and derives decision projection lower bounds without a least-occurrence assumption. The actual finite minimizer is connected to these semantic contracts. [OR4CoreBounds](NPFormal/OR4CoreBounds.lean) closes the full retained decision vector (5,2,6), verifies the matching two-clause splitter on all inputs, and reduces every three-clause uniform OR4 zero-core to at most two active helpers. The monotone/full-capacity and private-unit/core-capacity proofs below now close all three coordinates for exact and strict-division targets.

CoreFixtures adds 1,380 arbitrary-relation profiles, 6,114 actual CNFs and 1,365 nested-fiber profiles, with 711,020 valuation comparisons. Cases include complete tiny CNFs, raw repeated/signed clauses, all 396 named small-core placements, all 577 normalized outside clauses on three fresh helpers, free helpers, duplicate world inventories, an incomplete-inventory counterexample, a width-equality counterexample and a pure-autarky count-loss example. The current total is 8,228,034 comparisons across all fixtures. [Full statement, proof and limits](../research/retained_or4_cores.md).

[MonotoneFibers](NPFormal/MonotoneFibers.lean) and [UniformPorts](NPFormal/UniformPorts.lean) prove that a narrow uniform encoding rejecting zero needs a negative boundary literal: monotone equal-cardinality fibers would otherwise have a common helper witness forbidden by the width obstruction. A minimal zero-core therefore must be proper. [OR4CoreGeometry](NPFormal/OR4CoreGeometry.lean) proves full helper capacity in a two-row core when all but one port are true. The negative literal in the sole outside clause then creates a full-capacity fiber, excluding every three-clause uniform competitor. OR4CoreBounds.uniform_clause_minimum closes the all-helper four-clause minimum for every positive integer factor. The private-unit/core-capacity proof below closes the occurrence coordinate. Neither proof depends on the finite case classification.

## Complete retained-port OR4 minima and ordinary witness maps (2026-11-04)

[PrivateUnit](NPFormal/PrivateUnit.lean) gives a model/tag bijection inside every retained-port fiber. It shares the generic forced-coordinate equivalence and variable-domain unit semantics in [UnitElimination](NPFormal/UnitElimination.lean). A kept declared bit becomes free, so each fiber doubles; the tag and both inverses are proved. Exact parameter partitions give N'=N, M'+A=M and L'+B=L, where A counts satisfied rows and B counts all their occurrences plus occurrences of the fixed variable in retained rows. The exact width is the maximum trimmed row length among retained rows, with maximum zero for an empty family; it does not increase. A present unit strictly decreases L.

[CoreCapacity](NPFormal/CoreCapacity.lean) proves a constraint-independent two-world core bound and a complete-world checker. A core of at least three rows must use at least two active private variables, even with arbitrary declared unused helpers. The joint-representative premise is guarded by a four-world rowwise counterexample. [LayoutCosts.sublist_slack](NPFormal/LayoutCosts.lean) supplies generic minimum-cost accounting for omitted constraint occurrences.

[OR4Occurrence](NPFormal/OR4Occurrence.lean) combines the proper-core, capacity and private-unit results to prove L>=10 for every positive uniform factor and every helper count. This closes the simultaneous exact (5,4,10) and strict-division (6,4,10), attained at q=2, minima. The decision (5,2,6) minimum remains separate. [OR4Witnesses](NPFormal/OR4Witnesses.lean) proves both ordinary-target witness maps: the exact helper is x1 OR x2, and the unused second strict helper is its explicit tag. These are actual formula-model predicates with both inverse laws.

OccurrenceFixtures checks 3,095 exact parameter profiles and 4,200 boundary fibers: 418 positive and 3,782 zero, with every product witness and inverse checked independently. This adds 26,048 unit valuations, 112 actual source/target codec valuations and 10 guard comparisons. Cases include repeated/contradictory units, empty residual clauses, unused helpers, the missing-unit factor counterexample, the one-port boundary and q=0. Together with the expanded core fixture the total is 2,619,836 comparisons. Guarded isolated/recursive compiler and graph/arithmetic layouts and machine-runtime refinements remain open. The independent retained-port OR4 compiler class is now closed below.

## Concrete private layouts and OR4 compiler optimality

[PrivateLayout](NPFormal/PrivateLayout.lean) gives structural source/private IDs, disjoint heterogeneous blocks, signed source wiring, actual emitted CNF semantics, both ordinary-model inverse maps and exact clause/occurrence sums. Decision and uniform witness gluing now reach an ordinary flattened target. Empty families and zero-sized/unused blocks are included without assignment enumeration in the structural allocator.

[FlatPadding](NPFormal/FlatPadding.lean) proves finite-domain one-bit padding with unchanged natural variable IDs, both witness inverse laws and exact count doubling. [OR4Compiler](NPFormal/OR4Compiler.lean) compares the actual forward-ID compiler with emitted independent raw four-port competitors. Exact (N,M,L)=(n+m,4m,10m) and strict uniform (n+m+1,4m,10m) are optimal within this class. Decision bounds, matching (n+m,2m,6m) emission and signed-wiring correctness are also proved. Strictness needs at least one extra bit beyond the m local exact helpers; one global free bit attains it. This strict point is dominated by exact encoding and is not a new production portfolio recommendation.

LayoutFixtures adds 441 profiles/8,512 valuations, all 3,750 valid model bridges, three whole-formula nonuniform count witnesses, two shared-division size savings and eight actual forward-compiler profiles/606 valuations/164 valid witnesses. Every target assignment and both inverse maps are checked independently. The total is 8,228,034 valuation comparisons and 2067 audited declarations. [Quantified class, proof and limits](../research/or4_compiler_layout.md). Isolated/recursive layouts, graph/arithmetic adapters, machine runtime and full-grid optimality remain open.

Eight deliberately corrupted layout/codec fixtures must also be rejected, covering coordinate overlap, changed signs, false inverse/cost/tag data and missing boundary/assignment inventories.

## Hamiltonian position encodings

[PermutationMatrix](NPFormal/PermutationMatrix.lean) proves the actual interleaved pairwise exactly-one CNF/permutation bijection, including the unique empty matrix. [FiniteCNF](NPFormal/FiniteCNF.lean) gives structural variable reindexing and the ordinary CNF/SAT bridge. [HamiltonianMatrix](NPFormal/HamiltonianMatrix.lean) proves wraparound adjacency, root and strict undirected orientation clauses, then both ordinary matrix/cycle inverse maps. [HamiltonianEncoding](NPFormal/HamiltonianEncoding.lean) closes canonical H01 to SAT and 3-CNF in both graph directions, including the exact false target below minimum cycle size and arbitrary-size finite count equality.

[FinitePairCounts](NPFormal/FinitePairCounts.lean), [ClauseCosts](NPFormal/ClauseCosts.lean) and [HamiltonianBounds](NPFormal/HamiltonianBounds.lean) prove the pair/orientation/nonarc counts and full output parameters. Raw N=n^2, M=2n+2nP+nQ+1+O and L=2n^2+4nP+2nQ+1+2O; exact prefix compilation adds E=2n*max(n-3,0) variables, 3E clauses and 6E occurrences. These are exact construction sizes, not an optimality assertion.

HamiltonianFixtures adds 531 complete matrix valuations and 88 graphs, all directed/undirected graphs through n=3 plus six n=4 cases. It checks 3,508 source functions and 121,748 target assignments, both witness directions, complete independent model counts for both encodings on every graph, and six corruption rejections. Four-vertex target assignments are sampled; the full target model sets are independently enumerated. Empty graphs, directed/undirected two-cycle differences and canonical triangles are explicit boundaries. Current totals: 2067 audited declarations and 8,228,034 valuation comparisons. [Statement, exact scope and remaining graph obligations](../research/hamiltonian_matrix_proof.md).

## Hamiltonian symmetry and count recovery

[CyclicPositions](NPFormal/CyclicPositions.lean) and [InvolutionNormalization](NPFormal/InvolutionNormalization.lean) give structural modular coordinates and a generic free-involution/canonical/tag equivalence. [TraversalSymmetry](NPFormal/TraversalSymmetry.lean) proves rotation, reversal and dihedral witness products, with exact reconstruction tags k, Bool and phase*n+k. Generic constrained-matrix and matrix-to-SAT helpers now serve both canonical and noncanonical proofs.

[HamiltonianVariants](NPFormal/HamiltonianVariants.lean) closes ordinary SAT/3-CNF witness/tag/count/parameter laws for the omitted-root/orientation variants: directed factors 1/n and undirected factors 2/2n. Small false branches declare factor one. [FiniteGraphCounts](NPFormal/FiniteGraphCounts.lean) proves doubled symmetric edge counts and the retained-vertex injection bound. [BidirectedHamiltonian](NPFormal/BidirectedHamiltonian.lean) proves the native factor-two graph map, its small shortcut, n'=n/m'=2m, recovery and the n-vertex coordinate optimum under explicit injective retention. Edge/unrestricted optima are separate.

SymmetryFixtures checks 4,331 generic profiles/17,066 worlds, all 872 permutations through six vertices and 76 native bidirection graphs through four vertices. HamiltonianVariantFixtures checks 176 profiles, 7,016 source and 243,496 target valuations, all 300 source/tag products and all 300 target reconstructions. The positive cases include factor-one equality and 24 smaller strict-division comparators. Twelve corrupted symmetry/tag/coverage cases must be rejected. Shared [graph case support](NPFormal/Testing/GraphCases.lean) is built separately and reused by the old canonical fixture.

The current total is 2067 audited declarations and 8,228,034 valuation comparisons. [Proof and limits](../research/hamiltonian_symmetry_proof.md). Python registry factor programs and explicit runtime tags are now admitted and compared directly with Lean fixtures. Direct H02 splitting and its uniform-template vertex bound are closed below; no global grid upgrade or mathematical novelty is claimed.


## Direct cycle splitting and its uniform-template vertex minimum

`TraversalNeighbors`, `SplitPathGraph`, `SplitPathContraction` and `DirectedSplit` now prove actual predecessor/degree-two forcing, arbitrary-size expansion/contraction, both ordinary witness inverse laws, count equality and the 3n vertex parameter, including empty small graphs. `TwoPortObstruction` and `UniformCycleTemplate` prove that every correct identical simple port template with the prescribed external wiring has at least three vertices per copy. The exact three-vertex path attains that vertex-coordinate minimum for decision, exact and positive-uniform contracts. The full edge vector and simultaneous uniform-template size minimum are now closed below. Unrestricted optimality remains separate.

`SplitFixtures` adds 73 graph profiles, 2,514 source and 211,005 target function comparisons, both inverses for all 24 source/target models, 636 exact emitted-edge comparisons and seven corruption rejections. Target functions are exhaustive through source order two; larger profiles use independently reproduced structured samples and complete native model enumeration. The two template obstructions have 46,943 separately counted functions, excluded from the pointwise valuation total. The audit now checks 2067 declarations and 8,228,034 valuation comparisons. [Proof, class and remaining obligations](../research/hamiltonian_split_proof.md).


## Generic template edges and simultaneous H02 sizes

`FiniteEdgeCodes` and `TemplateEdgeCounts` prove canonical unordered-edge normalization and a general internal-edge/source-arc bijection. For every simple k-vertex template (k>=2), M=n*e_template+m, including empty source universes and opposite source arcs. `TemplateCostBounds.split_parameters` and `small_parameters` close H02's complete destination vector. Correctness forces at least two internal edges per template, giving the matching simultaneous (3n,2n+m) minimum in the identical simple port-template class. Decision and positive-uniform classes allow the exact construction with factor one; no strict-factor attainment or unrestricted reduction optimum is asserted.

`TemplateEdgeFixtures` exhaust 74 simple template tables over every source digraph through order three: 5,180 profiles, 298,794 unordered-pair valuations, 57,084 diagonal valuations and all 55,709 edge-code products/reconstructions. Seven additional corruption checks cover counts, roles, source directions, missing inventories, self-loops and empty graphs. Current totals are 2067 audited declarations and 8,228,034 pointwise comparisons. [Statement and limits](../research/hamiltonian_split_proof.md).


## Hamiltonian/TSP cost closure (2026-11-04)

Generic positive unsigned-width minimality and weighted-sum shift, below-minimum and tight-support laws are proved. Both H05Z zero/one and H05 positive metric ordinary-tour bijections, counts and complete parameters are proved. H05Z attains the complete unsigned-format payload minimum under injective source-vertex retention; H05 has a separate positive-alphabet bound assuming nominal cost capacity at least two and budget at least target order. This is not optimality over all metric encodings or arbitrary reductions. The existing native tight-support branch has a proved semantic witness equivalence; mutable implementation and performance remain open. [Complete statement and independent boundary evidence](../HAMILTONIAN_COSTS.md).


## Graph-subset dualities (2026-11-04)

All six direct clique/independent-set/vertex-cover maps now have arbitrary-size ordinary Boolean-subset bijections, finite count equality and full destination vectors for every signed threshold. Shared graph-complement cardinality, positive signed/common-field width minima and subtraction bit growth are proved. Retained-vertex/same-threshold format minima are separate from the stronger fixed-codec theorem: a graph independent of k, fixed labels/converter/bound map and pointwise correctness for all signed k force every offdiagonal adjacency bit. This proves matching edge counts and minimum fields in that class. Candidate witness inverses and factor-one uniqueness on positive instances are proved. Aggregate counts, a restrictive single threshold, alternate codecs, extra vertices and decision-only existence equivalence do not satisfy that class. [Statement, boundaries and limits](../SUBSET_DUALITY.md). Subset ILP closure is recorded below; subset CNF and native mutable-state refinements remain open.


## Ordinary Boolean ILP and direct subset adapters

The [subset-to-ILP closure](../SUBSET_ILP.md) adds actual integer dot-product semantics, shared signed-field minima, empty/singleton witness resolution, all three V03 ordinary witness bijections, exact counts and complete piecewise size formulas. The compact implementation removes vacuous cardinality rows and resolves proved empty/unique boundaries. Its size vector never exceeds the literal reference. Constant true/false formats attain matching generic lower bounds; general row optimality, alternate codecs and sparse formats remain open. Independent fixtures add 210,570 pointwise comparisons, 6,822 compact/reference profiles, 289 ordinary ILP profiles and fifteen rejected corruptions.


## Boolean ILP polarity and registered field scenarios

All six registered V03/V03U maps now have ordinary witness/count proofs and complete destination vectors under Boolean variable complementation. Shared proofs cover arbitrary masks and signed ILPs, exact fields from conflict-shape statistics, a one-bit RHS/graph-witness equivalence, matching conditional fixed-row minima, the complete cardinality-only field frontier and its dense-payload minimum. The actual default never increases reference dense payload; the unit mode has both fields at most two bits for every source. The prefix choice can miss an existing better mask, retained as a positive control. Other matrices/codecs, strict-factor minima, sparse formats, machine runtime and full-grid closure remain open. [Statements and proof modules](../SUBSET_POLARITY.md). New fixtures add 572,614 pointwise comparisons, 6,822 registered construction profiles, all 22,809 masks on 1,539 small graph profiles, 1,043 generic signed-ILP/mask profiles, both typed inverses and 23 rejected corruptions. There are 147 positive prefix-suboptimal controls. The identity-row fixtures remain explicit baseline checks.


## Checked masks, graph certificates and isolated OR ILPs (2026-11-05)

[SubsetChecked](NPFormal/SubsetChecked.lean) closes the actual six registered greedy-improved maps: ordinary witness/count laws, arbitrary-mask vectors, dominance over the prefix and inherited field/payload bounds. The validity check is proved for every proposal. [CliquePartitionCertificate](NPFormal/CliquePartitionCertificate.lean) has a Boolean checker equivalence, exact independent/cover spectra and constructive fixed-row optima from matching certificates. A larger positive greedy failure remains explicit. [Checked mask scope](../CHECKED_MASKS.md).

[ILPCountBounds](NPFormal/ILPCountBounds.lean) proves arbitrary-matrix N/M/field/dense-payload minima for isolated OR-k at k>=2, matching exact/strict ordinary witness codecs and separate decision elimination. [SubsetOR](NPFormal/SubsetOR.lean) proves the actual cardinality frontend's all-n count bridge and its attained dense-format coordinates at n>=2. NNZ and whole-primitive optima are separate. [Full statement](../ILP_COUNT_BOUNDS.md).

The new certificate/OR fixture has 2,347 certificate profiles (39 accepted, 2,308 rejected), 294 constructed masks/2,218 target worlds, and 4,092 OR source/exact/strict valuations. Sixteen corruptions are rejected. The updated polarity fixture checks 22,809 arbitrary proposals, fixes 147 small prefix misses and rejects 30 corruptions. A proved adjacency cache and materialized proposal bits reduce repeated fixture work; Lean is invoked directly so a timeout stops the checked worker. These fixture optimizations do not change model inventories. Main Python refinement, remaining arithmetic-CNF/layout adapters, machine runtime and full k=50 closure remain open.


## Joint full-adder and reusable counted exclusions (2026-11-05)

[WitnessCover](NPFormal/WitnessCover.lean) checks all required positive-fiber witness choices and weighted cover leaves. [BoundedCatalogue](NPFormal/BoundedCatalogue.lean) connects complete finite catalogues to every raw signed/repeated width-bounded clause, preserving semantics with nonincreasing row and occurrence cost. Discovery is untrusted; the Lean kernel checks the resulting certificate.

[FullAdderCell](NPFormal/FullAdderCell.lean) proves the actual three-helper/ten-clause/thirty-occurrence emitter for arbitrary signed/aliased inputs, both ordinary witness inverse laws, exact counting, an explicit strict Boolean tag and the arithmetic/core-adder identity. [FullAdderBounds](NPFormal/FullAdderBounds.lean) proves matching minimum-variable Pareto points (6,10,30) for decision/exact and (7,10,30) for strict division, for retained five-port width-three projection templates. M/L bounds apply at those minimum variable counts. The strict form is dominated and remains a reference.

The 117 generated catalogue/exclusion modules are compiled serially under the same two-billion-byte process-tree limit. `AdderFixtures` independently compares 576 signed/aliased exact/strict profiles, all their source/tag and target worlds, both inverse maps, every raw catalogue code and all semantic entries on five through seven coordinates. This adds 656,048 pointwise comparisons; 21 deliberate corruptions must be rejected. The complete run and actual peak memory are recorded in verification.json.

The joint cell is now the shared Python arithmetic default. The word/comparator follow-up below closes those backend adapters. This does not close complete mixed-row layout refinement, constant-carry or dead-output optimization, larger-helper or alternate-codec frontiers, machine runtime or the remaining k=50 obligations. [Precise statement, formulas, prior art and evidence](../ARITHMETIC_CIRCUITS.md).


## Functional programs and half-adder bounds (2026-11-05)

[FunctionalBlocks](NPFormal/FunctionalBlocks.lean) proves arbitrary functional blocks, old-CNF framing, absolute-dimension heterogeneous programs, concatenation, source preservation, final assertions, ordinary witness inverses, exact counts, one global factor-two tag and additive costs/widths. [HalfAdderCell](NPFormal/HalfAdderCell.lean) instantiates it for arbitrary signed/aliased half-adder inputs. [HalfAdderBounds](NPFormal/HalfAdderBounds.lean) proves minimum-variable Pareto points (4,6,16) exact/decision and (5,6,16) strict in the four-retained-port width-three class. M/L minima are conditional on the minimum variable count; larger-helper frontiers and whole-word optimality remain open.

[BlockFixtures](BlockFixtures.lean) compares actual Python emission with 65 programs and 2,424 exact/strict profiles, every source/tag and target assignment, both ordinary inverses, initial and final constraints, zero dimensions/blocks and complete half-adder catalogues. There are 195,752 additional predicate/world comparisons, 955 positive strict pairs and 23 corruption guards. [Independent checker](check_blocks.py) uses an integer arithmetic oracle. Four additional certificates are replayed; [generic catalogue exporter](catalogue_export.py) supplies complete raw width-three reflection. The source catalogue is untrusted until its kernel completeness and every exclusion pass. The canonical totals are 2,067 audited declarations and 8,228,034 valuation comparisons. Actual word/comparator refinement is closed below; complete mixed-row refinement and the full k=50 grid remain open. [Exact contracts, costs and prior art](../ARITHMETIC_CIRCUITS.md).


## Actual word and comparator backend (2026-11-05)

[BooleanCells](NPFormal/BooleanCells.lean), [WordCircuits](NPFormal/WordCircuits.lean), [GuardedPrograms](NPFormal/GuardedPrograms.lean), [ConstantComparison](NPFormal/ConstantComparison.lean) and [ArithmeticCircuits](NPFormal/ArithmeticCircuits.lean) prove the actual signed/aliased old-coordinate word wiring, integer/modular sum and overflow, unsigned comparison, modular sum/comparison, raw assertion order, ordinary exact/strict witness inverses, counts and complete N/M/L/width formulas. Integer sum/comparison requires no overflow. [MemoizedPrograms](NPFormal/MemoizedPrograms.lean) proves cached-vector evaluation and its encoded witnesses equal the original extensional evaluator for arbitrary programs and dimensions.

[CircuitFixtures](CircuitFixtures.lean) and its [independent checker](check_arithmetic_circuits.py) add 1,409,740 predicate/world comparisons across 7,312 exact/strict profiles. Scope is explicit: 7,020 complete small-world profiles, 280 sampled large-word profiles and 12 cost-only wide-ID profiles. Both inverse maps, 1,517 positive count-doubling pairs, 2,133 zero pairs, 90 zero-width profiles, unused coordinates, signed aliases and failed no-overflow controls are checked. Twenty-four corruptions are rejected. The canonical audit now contains 2,067 declarations and 8,228,034 valuation comparisons. No word/comparator optimum follows; endpoint/context specialization, repeated weighted sums, the complete mixed-ILP frontend and the remaining k=50 grid are open. [Contracts, raw formulas and boundaries](../ARITHMETIC_CIRCUITS.md).

## Complete mixed-ILP proof layer (2026-11-05)

The full signed ILP-to-SAT constructor now has universal Lean proofs for both clause-recognizing and arithmetic policies, raw/prefix-three modes, ordinary exact witness inverses and one global factor-two reference. Repeated weighted sums establish integer meaning from the chosen no-overflow capacity. Guarded concatenation preserves actual assertion/gate order; the hybrid compiler allocates a shared false bit exactly when needed. Full N/M/L polynomials and the exact raw maximum width include vacuous/false/free-variable branches. The actual default N/M/L and binary ID width are no larger than the arithmetic reference for every input; raw long-clause width is a separate tradeoff. These are constructor comparisons, not unrestricted optima.

The new implementation evidence distinguishes 2,820 complete tiny-target profiles, 1,676 complete-native-model-set profiles with sampled invalid worlds, and 24 cost-only profiles: 565 cases / 4,520 profiles, 41,728 source worlds, 493,859 target worlds, 35,316 ordinary inverse/model checks and 28 corruption guards. The exact and strict forms share each source case; 1,856 positive pairs show the strict count doubles, and 392 pairs remain zero. Huge ID headers are never assignment-enumerated. Exact dominates the strict free-bit reference, so no dominated primitive is registered. See the ILP/CNF guide for formulas and source links. Machine runtime, contextual word optimization, remaining family adapters and the whole k=50 closure remain open.

## All-helper projected clause-width closure (2026-11-14)

The retained half/full-adder and AND/OR/XOR relations now have a matching maximum-clause-width minimum of three for every coordinate-projected representation, with no helper-count bound. Exact positive and arbitrary positive-uniform fibers inherit the decision obstruction; actual pure and factor-two constructions attain the width bound. Complete-world prefix/wanted codec laws connect the existing adder catalogue contracts for all helper counts and positive requirements. Generic actual fiber enumeration, padding and coordinate reindexing supply reusable typed inverse/count transport. This proves the width coordinate in that class, not larger-helper M/L frontiers, nonlocal codecs, alias/constant-context minima or unrestricted transformation optima.

The canonical implementation checks execute both typed inverse maps in 14 complete cell profiles and 6,200 transport profiles over all 522 tiny normalized CNFs, including empty/false/free/aliased-boundary cases. There are 3,985 codec checks, with wide samples explicitly separated from complete small cases, and 45 corruption guards. See the projected-width guide for the exact scopes, source files and counts. The standard majority-closure argument carries no new mathematical novelty claim. Full k=50 proof closure remains open.

[Projected-width proof and evidence](../PROJECTED_WIDTH.md).
## Seeded weighted-word extension (2026-11-14)

`SeededWords` removes the first zero-word addition and proves the exact 3W/10W/30W saving against the retained reference. `SeededRows` proves modular and capacity-guarded integer semantics, both typed ordinary counting maps, factor-two division and exact costs. The shared `WeightedRows.compareWord` proofs apply to any total word program. `SeededRowFixtures` independently checks the actual Python helper, all small model sets and both inverse directions. [Scope and pending complete-ILP promotion](../SEEDED_ARITHMETIC.md).



## Sum-only parity and helper-slice closure (2026-11-14)

The four-distinct-port width-three parity cell now has ordinary-CNF minimum-variable Pareto proofs: decision/exact (5,8,24), strict uniform (6,8,24) with forced factor two. At the one-helper minimum, every decision representation is automatically exact. Generic raw helper restriction, ordinary boundary/fiber bijections and the isolated-model clause bound are reusable. The signed/aliased native two-XOR sum-only program has both inverse/count/size proofs and exact canonical row correspondence. Larger-helper M/L tradeoffs, width-four or alternate decoders, contextual alias optima, complete endpoint word wiring and full k=50 closure remain open. The existing full word/ILP layout has not been replaced.

[Exact proof scope, parameters, prior art and independent boundary tests](../PARITY_SUM.md).


## Parameterized endpoint word and row proofs (2026-11-14)

The signed/aliased modular word constructor now has all-width semantics, ordinary exact/tagged witness/count maps, raw/framed N/M/L formulas and proved endpoint savings against the retained full-cell loop. A backend interface shares seeded accumulation and comparison proofs across both constructors; the reference instantiation equals the existing seeded emitter literally. The explicit modular Python word/row helper is independently checked. The registered default ILP constructor now uses the modular seeded accumulator. Shared mixed/hybrid frontend proofs, grouped costs, default low-width admission and reference dominance are complete. Larger-helper/context tradeoffs and whole-word/global optimality remain open. See [MODULAR_ILP.md](../MODULAR_ILP.md).

[Exact scope, vectors and implementation evidence](../WORD_ARITHMETIC.md).


2026-11-14 integration: [modular ILP backend and exact grouped vectors](../MODULAR_ILP.md) are now shared across reference/default constructors. The canonical two-bit modular-addition proof establishes the retained width-three private-variable minimum, with M/L, strict-factor minima and broader optima still open. RR020/RR021 record novelty as unestablished.


## Signed-ILP field frontiers and unit-RHS equality

Seven shared modules add the complete retained XOR field/NNZ/payload Pareto
classification, general signed-equality ordinary witness/count/field maps,
declared subset-sum adapters and arbitrary-ILP free-bit division. The two new
typed fixture programs check complete small worlds and native model sets.
See [frontier scope](../PROJECTED_ILP.md) and [equality formulas](../UNIT_RHS.md).
