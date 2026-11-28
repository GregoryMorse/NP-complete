# Counted arithmetic circuits and scoped cell optima

Snapshot: 2026-11-05. The shared Python word emitter now uses the joint full-adder cell. Its independent predictors and primitive/route formula ledgers use the same **3 fresh variables, 10 clauses, 30 literal occurrences per bit**. The five-gate `(5,17,45)` cell remains an explicitly requested `encoding='gates'` reference. It is not retained as a Pareto alternative to the joint cell.

## Direct cell and ordinary counts

For existing signed input literals A, B, C, allocate fresh P, S, T in that order. P is B xor C, S is A xor P, and T is the majority of A, B, C. Emit these raw ternary clauses:

```text
( A,-S, P)  (-A, S, P)  ( B, C,-P)  (-B,-C,-P)  (-B, C, P)
(-C, T, P)  ( B,-T, P)  ( A, S,-P)  (-A, T,-P)  (-S,-T,-P)
```

The definition is joint: it need not include separate complete definitions for each intermediate gate. Every assignment of all n original coordinates has exactly one extension. The ordinary source/target maps are structural, preserve original free bits and have both inverse laws. Signs and identified inputs are allowed by the semantic theorem; raw repeated/tautological emitted rows are retained for exact accounting. In Python, invalid input literals are rejected before allocating anything.

| Form | N | M | L | maximum width | variable ID bits | target witness bits |
|---|---|---|---|---|---|---|
| Exact joint cell | n+3 | 10 | 30 | 3 | max(1,bit_length(n+3)) | n+3 |
| Factor-two reference | n+4 | 10 | 30 | 3 | max(1,bit_length(n+4)) | n+4 |
| Five-gate reference | n+5 | 17 | 45 | 3 | max(1,bit_length(n+5)) | n+5 |

The factor-two form adds one unconstrained, explicitly counted bit. Its target models correspond to `(original assignment, Bool tag)`; divide by two to recover the original count. It is a separate mathematical reference for the strict contract, not an active reduction variant: the exact form is smaller. When decision and exact interfaces use the same physical algorithm, they share that construction; no distinct nonparsimonious algorithm is asserted. All counted positive cell cases have equal exact counts and strictly larger factor-two counts.

For the current raw width-W word loop, a shared false constant contributes one variable, clause and occurrence. Thus a fresh circuit with n inputs has:

```text
N = n + 1 + 3W,    M = 1 + 10W,    L = 1 + 30W.
```

W=0 emits no cell and retains the shared false unit. Within a larger circuit, charge the false constant once, not once per addition. With F bit cells, ordinary AND/OR/XOR gates and constant-comparison gates have the separate terms in [REDUCTION_FORMULAS.md](REDUCTION_FORMULAS.md). In the mixed ILP frontend the exact coordinates are:

```text
N = n + delta + 3A + G + S
M = delta + 10A + 3G + Z + C + 3S
L = delta + 30A + 7G + 2Z + H + 6S
```

A=sum(q_j W_j), G=sum(W_j-1), Z=sum(W_j-popcount(B_j)) over arithmetic rows; C and H count direct clauses and their occurrences, and S counts their prefix helpers. The impossible branch is `(0,1,0,0)` in N/M/L/width. All source dimensions, bit widths, row statistics and constant branches remain defined in [ILP_CNF.md](ILP_CNF.md).

## What is optimal

[FullAdderBounds](formal/NPFormal/FullAdderBounds.lean) fixes five distinct boundary coordinates `(A,B,C,S,T)`, with the relation `A+B+C = S+2T`, and permits arbitrary raw CNF rows of width at most three on those ports and declared private Boolean helpers. The decoder projects onto those five ports. Empty clauses, duplicates, tautologies, signed literals, unused helpers and arbitrary numbers of clauses are included.

- Decision and exact counting need at least one private helper. At that minimum, **N/M/L=(6,10,30)** is attained and each coordinate is minimal.
- Any strict uniform multiplier is at least two. Two private helpers are necessary, and **(7,10,30)** is attained at factor two. At those slots the M/L lower bounds even allow nonuniform positive fibers, provided each has at least two models.
- `decision_pareto` and `strict_pareto` exclude a dominating vector over every helper count in this template: a candidate with no more variables is forced to the minimum helper count and cannot reduce M or L.

These are Pareto points with minimum variable count. Clause/occurrence tradeoffs at larger helper counts are not completely classified. Different boundary codecs, width four, contextual simplification, shared cells, aliased input ports and whole-word/global reduction optima are separate classes. Correctness on aliased inputs does not make the independent-port optimum a lower bound for aliases.

The strict reference is dominated by exact when the contracts are compared under the project's retention policy. Its proof still closes the distinct strict-contract question. No primitive or route is promoted to unrestricted optimality.

## Reusable checker and evidence

[FunctionalBlocks](formal/NPFormal/FunctionalBlocks.lean) is the shared composition interface. A `Block n h` supplies actual rows and a total helper function with a proved iff. `Program n N` sequences heterogeneous blocks at absolute dimensions, so later blocks can read any earlier result. Concatenation preserves evaluations and rows; its M/L costs add exactly. Arbitrary old CNF is framed without changing its model count, and final assertions select exactly the original assignments whose deterministic outputs satisfy them. Both ordinary witness inverses, original-coordinate preservation, counts, widths and parameters are proved, including zero-dimensional and empty blocks. A strict reference uses one global Boolean tag rather than a tag at each cell.

The native [half-adder emitter](encodings/half_adder.py) allocates fresh S,T and emits:

```text
( B,-T)  (-S,-T)  (-A, B, S)  ( A,-B, S)  ( A, B,-S)  (-A,-B, T)
```

[HalfAdderCell](formal/NPFormal/HalfAdderCell.lean) proves the exact sum/carry semantics for arbitrary signed or aliased inputs. Its output vector is `N=n+2, M=6, L=16, width=3`, with original/target witness lengths n and n+2 and ID width `max(1,bit_length(n+2))`. One global strict tag gives N=n+3 and unchanged M/L/width. With two independent input bits, exact source/target counts are 4/4 and the strict target count is 8; in general they are `2^n/2^n/2^(n+1)` before assertions.

[HalfAdderBounds](formal/NPFormal/HalfAdderBounds.lean) proves minimum-variable Pareto points **(4,6,16)** for decision/exact and **(5,6,16)** for strict positive fibers at least two, attained by factor two. The class retains four distinct ports with `A+B=S+2T` and permits all raw width-at-most-three clauses. M/L minima apply at these minimum variable counts. Larger-helper frontiers, alternate widths/codecs, aliased contexts and whole-word optima remain separate. The exact construction dominates strict padding; no dominated primitive is registered. The six-clause construction is established prior art, P108.

[WitnessCover](formal/NPFormal/WitnessCover.lean) combines finite witness choices with the existing weighted cover checker. Every computed choice is checked. An obstruction supplies its actual forbidden assignment; a cover leaf checks clause and occurrence budgets. An omitted branch, interrupted search or numerical optimization status cannot establish a theorem.

[BoundedCatalogue](formal/NPFormal/BoundedCatalogue.lean) enumerates all raw bounded rows, reflects them into a semantic catalogue without increasing either cost, and transports the exclusion back to actual CNF formulas. Its `size_lower` theorem converts two checked budget exclusions into simultaneous M/L bounds. The [generator](formal/export_full_adder.py) exports four replayable certificates, complete five/six/seven-variable catalogues and checked prefix lemmas; small internal proof blocks keep verification within the 2 GB process-tree cap. Generated data is untrusted until the kernel and independent replay accept it.

[AdderFixtures.lean](formal/AdderFixtures.lean) and [check_adders.py](formal/check_adders.py) compare 576 exact/division instances, 6,000 source/tag assignments, all 48,000 target assignments, both ordinary inverse laws, 743 semantic catalogue entries and all 5,951 raw row codes. Catalogue and raw-row comparisons add 602,048 predicate/world checks. Twenty-one deliberate corruptions must be rejected. [test_witness_cover.py](tests/test_witness_cover.py) also compares the checker with complete tiny formula-subset spaces, rejects forged certificates, tests interrupted discovery, and exhausts signed/aliased cells and word boundaries. The authoritative aggregate audit is [formal/verification.json](formal/verification.json).

[BlockFixtures](formal/BlockFixtures.lean) and its [independent checker](formal/check_blocks.py) add 65 programs and 2,424 exact/strict profiles, complete source/tag and target worlds, both ordinary inverse maps, 16 zero-dimension cases, 76 zero-block cases, arbitrary initial constraints and final assertions. Positive strict pairs number 955; 514 profiles have no models. Two catalogues include every raw row code on four/five coordinates. There are 195,752 additional predicate/world comparisons and 23 corruption guards. The checker shares catalogue validation with the full-adder audit but uses an integer-arithmetic program oracle independent of both gate logs and clauses. [Native tests](tests/test_functional_blocks.py) also retain a count-preserving false gadget: deleting both binary half-adder clauses doubles every input fiber while allowing wrong retained outputs. A count divisor alone does not establish the prescribed output relation.

## Prior work and next obligations

P106 reports a ten-clause full-adder encoding; its exact width/helper convention still needs reconciliation with this one. P107 supplies prior proof-logging frameworks for arithmetic graphs. The construction is not claimed novel. The scoped lower-bound formalization and reusable three-contract certificates are recorded as a novelty candidate requiring a separate literature audit, [RR016](RESEARCH_RESULTS.md#rr016-counted-full-adder-template-pareto-points).

Repeated weighted sums and the complete mixed-row frontend are now proved; see the full-ILP section below. Before declaring a word layout optimal, handle its known-zero initial carry and unused final carry. The half-adder is available as a proved block; the word loop still uses the raw full-adder formula above. A sum-only final bit can use two XOR gates and omit the carry output; that changes the retained boundary and does not contradict the five-port cell theorem. Constant/alias contexts and alternate helper-count frontiers need their own closed forms and proofs. The whole k=50 grid, machine runtime and competitive solving performance remain open.

## Actual words, comparison and cached evaluation (2026-11-05)

[WordCircuits](formal/NPFormal/WordCircuits.lean) proves the actual Python LSB-first joint-cell loop for every width W. Inputs are signed references to coordinates existing before the call, including aliases and the shared false constant. Original coordinates, even unused ones, remain part of the counted witness. The output is `(A+B+C) mod 2^W` with the exact overflow carry. Both ordinary inverse maps, exact counts, one global independent division tag, output indices and width at most three are proved. The ith sum port is `n+2+3i` (one-based, i starting at zero) when the provided-carry loop starts with n coordinates. At positive width its last carry is `n+3W`.

[GuardedPrograms](formal/NPFormal/GuardedPrograms.lean) preserves the raw interleaving of assertions and gates, with ordinary model bijections, exact/tagged counts and additive sizes. [ConstantComparison](formal/NPFormal/ConstantComparison.lean) matches Python's MSB-first comparison: emit a guard at a zero bound digit before its AND; omit the final AND. It proves unsigned comparison for `0<=B<2^W`, including W=0. Let `G=max(W-1,0)` and `Z=W-popcount(B)` in the declared W-bit field:

| Construction | Destination N | Clauses M | Occurrences L |
|---|---|---|---|
| Word, provided carry | n+3W | 10W | 30W |
| Word, shared false | n+1+3W | 1+10W | 1+30W |
| Compare, provided equality flag | n+G | 3G+Z | 7G+2Z |
| Compare, shared false | n+1+G | 1+3G+Z | 1+7G+2Z |
| Sum then compare, one shared false | n+1+3W+G | 1+10W+3G+Z | 1+30W+7G+2Z |

Here n counts preexisting coordinates before the named constructor, and shared-false rows include that single allocation and unit clause. Provided-carry and provided-flag inputs have no constant overhead. Optional extra assertions add their own M/L. Each strict reference adds one unused coordinate to N, leaves M/L unchanged and multiplies the accepted count by exactly two. Exact forms dominate that padding, so it is proof evidence rather than another registered frontier entry. Witness lengths equal the declared source/target dimensions; variable-ID width is `max(1,bit_length(N))`. The raw maximum width can fall below three in degenerate cases; the proven uniform bound is three.

[ArithmeticCircuits](formal/NPFormal/ArithmeticCircuits.lean) proves the sum/comparison predicate `(A+B) mod 2^W <= BOUND`. Its integer version **requires A+B<2^W**. A positive failed-premise control is `1+1` at W=1 and BOUND=0: modular comparison accepts, ordinary integer comparison rejects. `ArithmeticRow.capacity` and `WeightedWords.no_overflow` now establish sufficient width in the full weighted frontend; a modular backend alone cannot establish its integer meaning.

[MemoizedPrograms](formal/NPFormal/MemoizedPrograms.lean) materializes each block's values once in a Vector and proves equality with the extensional program evaluator and the exact/strict encoded witnesses. Literal lifting uses the coordinate index directly; bounds are proof-only. This makes wide implementation fixtures practical without changing the checked semantics. No machine-time theorem or solver speedup is claimed.

The reusable [case library](testing/arithmetic_circuits.py), [stored inventory](fixtures/circuits/arithmetic_circuits.json), [Lean emitter](formal/CircuitFixtures.lean) and [independent checker](formal/check_arithmetic_circuits.py) compare the actual ordered signed clauses, output ports, whole size vectors, independent integer oracle, both ordinary inverse maps and factor-two recovery. There are 3,656 cases / 7,312 profiles: 7,020 complete small-world profiles, 280 explicitly sampled large-word profiles and 12 cost-only wide-ID profiles. They check 22,600 source worlds and 1,387,140 target worlds, including 1,517 positive strict pairs, 2,133 zero pairs, 90 zero-width profiles and 254 overflow-distinguishing worlds. Large tests include 65/128/129-bit words; 128/129-bit variable IDs are cost-only, with no claim to enumerate their assignments. Twenty-four deliberate corruptions are rejected. [Python boundary tests](tests/test_arithmetic_circuits.py) independently enumerate complete small target model sets, including the empty clause, no clauses, all eight ternary clauses and atomic rejection of malformed/future references. Empty words without a constant are identities; nonempty word/comparison calls require the constructor's false constant. Valid-input Python clause emission is unchanged.

Canonical build evidence is [formal/verification.json](formal/verification.json). These are universal correctness/count/size results, **not word or comparator optimality proofs**. Complete mixed ILP construction is now closed below. Contextual endpoint optimization, larger-helper frontiers and machine runtime remain open.

## Complete mixed-ILP proof layer (2026-11-05)

The full signed ILP-to-SAT constructor now has universal Lean proofs for both clause-recognizing and arithmetic policies, raw/prefix-three modes, ordinary exact witness inverses and one global factor-two reference. Repeated weighted sums establish integer meaning from the chosen no-overflow capacity. Guarded concatenation preserves actual assertion/gate order; the hybrid compiler allocates a shared false bit exactly when needed. Full N/M/L polynomials and the exact raw maximum width include vacuous/false/free-variable branches. The actual default N/M/L and binary ID width are no larger than the arithmetic reference for every input; raw long-clause width is a separate tradeoff. These are constructor comparisons, not unrestricted optima.

The new implementation evidence distinguishes 2,820 complete tiny-target profiles, 1,676 complete-native-model-set profiles with sampled invalid worlds, and 24 cost-only profiles: 565 cases / 4,520 profiles, 41,728 source worlds, 493,859 target worlds, 35,316 ordinary inverse/model checks and 28 corruption guards. The exact and strict forms share each source case; 1,856 positive pairs show the strict count doubles, and 392 pairs remain zero. Huge ID headers are never assignment-enumerated. Exact dominates the strict free-bit reference, so no dominated primitive is registered. See the ILP/CNF guide for formulas and source links. Machine runtime, contextual word optimization, remaining family adapters and the whole k=50 closure remain open.

## All-helper projected clause-width closure (2026-11-14)

The retained half/full-adder and AND/OR/XOR relations now have a matching maximum-clause-width minimum of three for every coordinate-projected representation, with no helper-count bound. Exact positive and arbitrary positive-uniform fibers inherit the decision obstruction; actual pure and factor-two constructions attain the width bound. Complete-world prefix/wanted codec laws connect the existing adder catalogue contracts for all helper counts and positive requirements. Generic actual fiber enumeration, padding and coordinate reindexing supply reusable typed inverse/count transport. This proves the width coordinate in that class, not larger-helper M/L frontiers, nonlocal codecs, alias/constant-context minima or unrestricted transformation optima.

The canonical implementation checks execute both typed inverse maps in 14 complete cell profiles and 6,200 transport profiles over all 522 tiny normalized CNFs, including empty/false/free/aliased-boundary cases. There are 3,985 codec checks, with wide samples explicitly separated from complete small cases, and 45 corruption guards. See the projected-width guide for the exact scopes, source files and counts. The standard majority-closure argument carries no new mathematical novelty claim. Full k=50 proof closure remains open.

[Projected-width proof and evidence](PROJECTED_WIDTH.md).
## Seeded row extension (2026-11-14)

The [first-term seeded weighted-word library](SEEDED_ARITHMETIC.md) now has Lean semantics, exact/factor-two count maps and a proved saving of one complete word addition for each nonempty row. It reuses the existing full-adder cells and comparator. Its Python helper is checked; promotion into the complete default ILP compiler and parameter ledger is now proved.



## Sum-only parity and helper-slice closure (2026-11-14)

The four-distinct-port width-three parity cell now has ordinary-CNF minimum-variable Pareto proofs: decision/exact (5,8,24), strict uniform (6,8,24) with forced factor two. At the one-helper minimum, every decision representation is automatically exact. Generic raw helper restriction, ordinary boundary/fiber bijections and the isolated-model clause bound are reusable. The signed/aliased native two-XOR sum-only program has both inverse/count/size proofs and exact canonical row correspondence. Larger-helper M/L tradeoffs, width-four or alternate decoders, contextual alias optima, complete endpoint word wiring and full k=50 closure remain open. The existing full word/ILP layout has not been replaced.

[Exact proof scope, parameters, prior art and independent boundary tests](PARITY_SUM.md).


## Parameterized endpoint word and row proofs (2026-11-14)

The signed/aliased modular word constructor now has all-width semantics, ordinary exact/tagged witness/count maps, raw/framed N/M/L formulas and proved endpoint savings against the retained full-cell loop. A backend interface shares seeded accumulation and comparison proofs across both constructors; the reference instantiation equals the existing seeded emitter literally. The explicit modular Python word/row helper is independently checked. The registered default ILP constructor now uses the modular seeded accumulator. Shared mixed/hybrid frontend proofs, grouped costs, default low-width admission and reference dominance are complete. Larger-helper/context tradeoffs and whole-word/global optimality remain open. See [MODULAR_ILP.md](MODULAR_ILP.md).

[Exact scope, vectors and implementation evidence](WORD_ARITHMETIC.md).


2026-11-14 integration: [modular ILP backend and exact grouped vectors](MODULAR_ILP.md) are now shared across reference/default constructors. The canonical two-bit modular-addition proof establishes the retained width-three private-variable minimum, with M/L, strict-factor minima and broader optima still open. RR020/RR021 record novelty as unestablished.
