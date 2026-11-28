# Numeric witnesses, fields and projected ILP row minima

Snapshot: 2026-11-14. Three existing primitives now have shared arbitrary-size
Lean proofs: indexed subset sum to Boolean ILP, knapsack to Boolean ILP, and
subset sum to knapsack. This adds proof coverage, not new registered transforms.
The implementation remains in [transforms/numeric.py](transforms/numeric.py).

## Exact constructions and parameters

For nonnegative indexed weights a and target T, subset sum emits the two rows
a*x<=T and -a*x<=-T. Knapsack with weights w, profits p, capacity W and goal P
emits w*x<=W and -p*x<=-P. Every witness remains the same n Boolean choices.
Zero and repeated items remain distinct indexed choices; the empty selection
and zero-variable instances are included. No positivity assumption on items is
introduced.

Let upper/lower be the source coefficient vectors and ceiling/floor the source
bounds. The complete target vector is:

| Destination field | Exact value |
|---|---|
| Variables / witness bits | n |
| Rows | 2 |
| Matrix | [upper, -lower] |
| RHS | [ceiling, -floor] |
| Nonzeros | nnz(upper)+nnz(lower) |
| Signed coefficient field bA | max(1, signed_width of every emitted coefficient) |
| Signed RHS field bR | max(1, signed_width(ceiling), signed_width(-floor)) |
| Dense integer payload | 2*n*bA+2*bR |

The signed width uses two's complement: -1 fits one bit, +1 needs two, and zero
occupies one bit. Empty coefficient data still uses a positive one-bit header.
The exact folds and payload are proved in `LinearPairs`; these are the existing
registry/formula conventions.

If source coefficient widths are b_u,b_l and bound widths b_c,b_f, then
bA<=max(b_u,b_l)+1 and bR<=max(b_c,b_f)+1. Thus the dense payload is at most
2*n*(max(b_u,b_l)+1)+2*(max(b_c,b_f)+1). Subset sum uses b_a and b_T in place of
the maxima. These encoded-size bounds are Lean proved. They do not prove a
machine runtime bound for the Python interpreter.

Subset sum to knapsack copies a into both weights and profits, T into capacity
and goal, and the original declared unsigned widths into the corresponding
four fields. This remains exact with padded input widths.

## Reusable formal structure

[LinearPairs](formal/NPFormal/LinearPairs.lean) proves signed lower/upper-row
semantics, ordinary identity witness inverses, exact finite counts, natural
weighted-sum meaning, fields, nonzeros and dense payload.
[NumericILP](formal/NPFormal/NumericILP.lean) models valid declared unsigned
source fields and supplies all three actual source-domain reductions, their
ordinary witness/count maps, destination vectors and polynomial bit bounds.

[ProjectedILP](formal/NPFormal/ProjectedILP.lean) proves an all-helper lower
bound for a specific retained relation: two distinct Boolean ports x,y with
x!=y. A single signed row has a private-variable minimizing assignment
independent of x,y. Accepting 01 and 10 while rejecting 00 and 11 contradicts
the resulting affine inequalities. Zero rows also fail. A matrix decomposition
proves that this applies to actual integer rows, with arbitrary coefficients,
RHS values and numbers of free private Boolean coordinates.

| Contract for the retained XOR relation | Attained variable/row coordinates |
|---|---|
| Decision | N=2, rows=2 |
| Exact counts | N=2, rows=2; each good boundary has one completion |
| Strict uniform division | N=3, rows=2; each good boundary has two completions |

Two rows attain the row bound in all three classes. Strict division needs at
least one private coordinate; the construction with h free private bits has
factor 2^h and exactly 2*2^h ordinary target models. Actual typed endpoint
codecs, both inverse laws and count equalities are proved. The two-item
subset-sum instance [1,1], T=1 is the exact attained client. The strict padded
reference is larger, so it is not added as a primitive.

This is not a general row optimum for every numeric instance. Nonprojective
recoding can represent the two XOR solutions with one unconstrained bit and
zero rows; that counterexample is tested. The complete retained-port signed-field/nonzero/dense-payload frontier is
now proved in [PROJECTED_ILP.md](PROJECTED_ILP.md). Sparse payload, alternate
codecs, special-case simplification and unrestricted transform optima remain
separate. [UNIT_RHS.md](UNIT_RHS.md) generalizes the unique forced bit to
arbitrary signed equalities and actual declared subset-sum sources. The threshold argument and constructions
are standard; no mathematical or literature-first novelty is asserted.

## Independent implementation evidence

The reusable [numeric inventory](fixtures/numeric/ilp_bridges.json) contains 1,617
cases: complete small sum/knapsack data, zero and repeated items, empty
instances, impossible bounds, padded unsigned fields, and power boundaries
through 2^128. The 1,835 direct profiles compare all 8,456 source and 8,456
target worlds, with 2,515 ordinary inverse checks in each direction. Of these,
1,148 profiles are positive and 687 have no models. Twenty-three deliberately
corrupted records must be rejected.

The separate projected-row client checks every target world for h=0..4:
124 target worlds, 20 boundary fibers and 62 ordinary inverse pairs in each
direction. Every positive strict profile has strictly more target models than
the same two-solution source and recovers the source count by division by 2^h.
Twelve corruptions must fail. Complete finite one-row signed-helper searches
and the nonprojective zero-row counterexample supplement the universal proof.

[BooleanWitnessFixtures](formal/NPFormal/Testing/BooleanWitnessFixtures.lean)
executes actual typed maps for any Boolean target relation. The independent
Python checkers use integer dot products and source-derived fields and compare
the production constructors. Full canonical build/axiom evidence is in
[formal/verification.json](formal/verification.json); its source hashes determine
whether this batch is currently admitted. Small testing alone does not replace
the universal proofs or complete the remaining k=50 obligations.


2026-11-14 partition integration: six canonical shared modules prove the actual
packed partition-to-Subset Sum map, both ordinary inverses, normalized/raw count
conventions, full vectors, polynomial payload and coordinatewise reference
dominance. Generic Subset Sum normalization has minimum actual unsigned fields
and certified target>total false-format minima, preserving zero-weight free
choices. [Proof scope and all-world implementation checks](SUM_NORMALIZATION.md).
The forward binary-tag constructor, remaining numeric adapters, machine runtime
and whole k=50 optimality/formal closure remain open.
