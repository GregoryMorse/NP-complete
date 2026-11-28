# Retained parity cells and reusable helper slicing

Snapshot: 2026-11-14. This closes a component proof, not the k=50 grid. The relation has four **distinct retained** Boolean ports `(a,b,c,s)` with `s = a xor b xor c`. The decoder projects those coordinates. Targets are arbitrary ordinary signed CNFs of maximum width three, including repeated literals/rows, tautologies and empty rows. Let `h` count private Boolean helpers, `N=4+h`, `M` clauses and `L` raw literal occurrences.

| Contract | Minimum variables | M/L at that variable minimum | Attaining factor |
|---|---|---|---|
| Decision equivalence | 5 | M >= 8, L >= 24 | Automatically exact |
| Pure parsimony | 5 | M >= 8, L >= 24 | 1 |
| Positive uniform division, q >= 2 | 6 | M >= 8, L >= 24 | Necessarily q = 2 |

Two fully defined XOR cells attain `(5,8,24)`; adding one independent bit attains `(6,8,24)` and doubles every valid boundary fiber. Both directions of each ordinary witness bijection and total counts 8/16 are proved. The padded form is larger and is retained as a counting/proof reference. It is not a useful additional production frontier variant.

The matching M/L lower bounds apply **at the minimum helper counts**. They do not exclude smaller M/L with more helpers. Maximum width at least three is proved under projection for every helper count, and positive uniform width-three representations satisfy `2*q <= 2^h`. Width-four direct parity `(4,8,32)`, alternate decoders, contextual aliases/constants, sharing across cells, whole-word size minima and unrestricted reductions require separate analysis. No solver-speed or construction-novelty claim follows.

## Proof structure

1. [CNFSlices](formal/NPFormal/CNFSlices.lean) restricts a raw formula to a complete helper assignment. Dropping boundary-only rows requires an explicit redundancy premise. A retained helper-containing width-three row becomes a boundary row of width at most two.
2. [FiniteCNFSlices](formal/NPFormal/FiniteCNFSlices.lean) connects ordinary `Fin (b+h)` assignments to boundary/helper pairs, with both model-map inverses and exact total/per-boundary fiber counts. This transport works for arbitrary finite CNFs, zero dimensions and unused coordinates.
3. [ParityCensus](formal/NPFormal/ParityCensus.lean) checks all 256 subrelations of four-bit even parity inside the Lean kernel. A majority-closed subrelation has at most four worlds; with a fixed coordinate it has at most two. [ParityRelations](formal/NPFormal/ParityRelations.lean) supplies the arbitrary-CNF/2-CNF bridge and the tautological short-implicate argument.
4. [IsolatedModels](formal/NPFormal/IsolatedModels.lean) proves a generic bound: a CNF with an isolated satisfying assignment on `n` coordinates needs at least `n` clauses. Flipping each coordinate identifies a distinct critical clause. This does not require normalization or bounded width.
5. [ParitySlices](formal/NPFormal/ParitySlices.lean) sums actual helper-slice counts. Capacity gives `8*q <= 4*2^h`. At the minimum helper counts every slice saturates four worlds. With one helper, existential decision correctness already forces exact fibers.
6. [ParityCostBounds](formal/NPFormal/ParityCostBounds.lean) applies the isolated-model bound to saturated slices, counts the retained clauses over all helper assignments and excludes short active rows. [ParityBounds](formal/NPFormal/ParityBounds.lean) states the ordinary-CNF decision/exact/strict minima and matching constructions.

The public minimum theorems are `decision_pareto`, `exact_pareto`, `strict_pareto`, `exact_optimal_at_minimum` and `strict_optimal_at_minimum`. Their variable-budget premises are essential. `minimum_decision_counted` is the automatic-parsimony statement. A decision-correct padded cell with an extra conditional helper restriction is also proved to have fibers 1 or 2 and **no** uniform divisor (`ParitySumCell.no_uniform_factor`). Aggregate counts alone cannot certify the desired contract.

## Native construction and parameters

[SumBit](formal/NPFormal/SumBit.lean) implements the actual two-XOR sequential program, including arbitrary signed/aliased preexisting inputs. It allocates two fresh coordinates, eight clauses and 24 occurrences. With `n` original coordinates, the ordinary exact vector is `(n+2,8,24)`; one global division bit gives `(n+3,8,24)` and factor two. A shared false bit, when requested, adds one coordinate/unit/occurrence. Original source clauses are framed with `GuardedPrograms.sourceAssertions`; their accepted source count is preserved.

[ParityNative.rows_equal](formal/NPFormal/ParityNative.lean) proves literal-for-literal equality between the native program and the optimal canonical cell after a coordinate permutation. The Python implementation is [sum_bit.emit](encodings/sum_bit.py), exposed as `CircuitCNF.sum_bit`. Existing full word/ILP constructors are unchanged; integrating the specialized endpoint needs its own complete wiring/cost proofs. [restrict_prefix](encodings/cnf_slices.py) supplies the reusable ordinary-CNF restriction operation.

With a framed source CNF having `(n,m,l,k)` coordinates, clauses, occurrences and maximum width, the complete raw vector is `(N,M,L,K)=(n+2+delta+tag, m+8+delta, l+24+delta, max(k,3))`. Here `delta` is one exactly when a new shared false bit is allocated, and `tag` is one for the factor-two reference and zero for exact counting. This follows from the generic framed/guarded additive parameter laws. No source assertion is omitted from M/L. This statement concerns raw source assertions; a separate long-clause prefix compilation has its own additional costs.

## Independent implementation evidence

[ParityFixtures](formal/ParityFixtures.lean) executes the actual typed Lean maps. Its [independent checker](formal/check_parity_slices.py) compares actual Python clauses, integer-parity predicates, complete model sets and both inverse directions. The pinned [input inventory](fixtures/circuits/parity_slices.json) contains:

- 2,209 signed/aliased/constant sum cases, paired exact/strict: 4,418 profiles, 28,752 source worlds, 295,488 target worlds and 21,522 inverse/model checks. There are 1,120 positive strict-doubling pairs and 1,089 zero pairs. Empty/false formulas, repeated/tautological clauses, all eight ternary clauses and each seven-clause omission are included.
- 1,620 slicing cases: all 522 normalized CNFs through two variables at every split, plus raw and canonical/nonuniform controls. These check 3,942 complete restrictions, 7,122 target worlds, 3,980 boundary fibers (567 positive and 3,413 zero) and 905 actual per-fiber inverse pairs, including zero boundaries/helpers.
- Both canonical counted forms, all target worlds and their inverse maps; the complete 256-subrelation parity census (67 closed relations, six maximum relations).

All 6,296 profiles are required exactly once; 165 corrupted records must be rejected. Twenty-one checked examples are retained in [parity_examples.json](formal/parity_examples.json). Five [Python test methods](tests/test_parity_slices.py) check the same native constructors, full tiny model counts, boundary inputs and atomic rejection of invalid input references. Universal Lean proofs and these finite Python checks are separate evidence.

Run `python -m np.tools.build_parity_fixtures`, `python -m unittest np.tests.test_parity_slices`, then `python np/formal/verify.py`. The canonical receipt is [formal/verification.json](formal/verification.json). Staged `ParitySliceCapacity.lean` now re-exports canonical lemmas; it adds no coverage.

## Prior art and remaining work

Two-XOR definitions and parity CNF encodings are established. [Emdin et al., MFCS 2022](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2022.47) give general auxiliary-variable size/width lower bounds; their PDF Theorem 1 includes `m >= 3n-9` (the metadata abstract omits the subtraction). [Gwynne and Kullmann](https://arxiv.org/html/1406.7398) distinguish representation size and propagation strength in XOR translations. See P109/P110 in [PAPERS.md](PAPERS.md). Neither citation supplies our exact scoped counted frontier by itself. Novelty of this project theorem/formalization is unestablished; no external code was adopted.

Next reuse the half-adder, full-adder and sum-only endpoint proofs in complete word/weighted-row layouts. Keep all-helper M/L tradeoffs, direct width-four alternatives, backend migration and remaining grid/solver proofs explicitly open.


## Parameterized endpoint word and row proofs (2026-11-14)

The signed/aliased modular word constructor now has all-width semantics, ordinary exact/tagged witness/count maps, raw/framed N/M/L formulas and proved endpoint savings against the retained full-cell loop. A backend interface shares seeded accumulation and comparison proofs across both constructors; the reference instantiation equals the existing seeded emitter literally. The explicit modular Python word/row helper is independently checked. The registered ILP constructor still uses the earlier accumulator; mixed-row promotion, universal low-width branch adapters and whole-word/global optimality remain open.

[Exact scope, vectors and implementation evidence](WORD_ARITHMETIC.md).
