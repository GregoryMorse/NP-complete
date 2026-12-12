# Exact-one and NAE triples to SAT

The six source relations include signed and positive exact-one, signed
and positive not-all-equal, and the two normalized NAE variants. Every
source witness assigns all its declared Boolean labels. A normalized
instance pins its first label to false when it has a first label. The
SAT and 3SAT adapters have the same emitted clause tape.

The audit verifies 136 registered compositions. Four source relations
contribute 90 routes within the selected k=50 grid. The two normalized
NAE relations contribute another 46 routes in the larger registry.

## Registered sizes and witness maps

Let $n$ and $m$ be the declared variable count and raw triple count.
Let $e$ be one if the input is normalized and $n>0$, and zero otherwise.

| Branch | Variables | Clauses | Literal occurrences | Maximum width |
|---|---:|---:|---:|---:|
| Recognized contradiction | 0 | 1 | 0 | 0 |
| Exact-one | $n$ | $4m+e$ | $9m+e$ | 3 if $m>0$, else $e$ |
| NAE | $n$ | $2m+e$ | $6m+e$ | 3 if $m>0$, else $e$ |

On the live branch each exact-one triple emits its original disjunction
and the three binary exclusions of two simultaneous true literals. Each
NAE triple emits its disjunction and the complement of that disjunction's
literals. The normalization pin contributes a negative unit. The witness
map is the identity on the complete assignment in both directions.

A triple with three copies of the same signed literal is contradictory.
The other guard recognizes every three-subset of the first five declared
labels as the support of a same-sign NAE triple. Each sign choice
forbids a monochromatic support. Every two-coloring of five labels puts
three in the same color. Both guards emit the single empty clause on zero
declared variables. This attains the false CNF minimum, since an empty
clause tape always has an assignment.

## Independent triple minima

With three distinct retained labels and no auxiliaries, the standard
exact-one block attains $(M,L,k)=(4,9,3)$, while NAE attains $(2,6,3)$.
The proof uses literal truth coordinates so sign and coordinate
renaming preserve the result. For exact-one, the all-false assignment
and each assignment with exactly two true bits require four different
rejecting clauses. A clause that rejected two of those assignments
would also reject a valid assignment formed from their coordinates.
The three valid neighbors of the all-false assignment force all three
variables into its rejecting clause. The two valid one-bit neighbors
of each two-true assignment force at least two variables into each
other rejecting clause. The two opposite constant assignments give
the corresponding NAE bound.

The width bound also holds when any number of fresh variables are
allowed and the target must realize the relation on the retained
labels by projection. Binary CNF relations and their projections are
closed under coordinatewise majority. Three single-true assignments
are accepted by both source predicates, and their majority is rejected.
This width lower bound applies to decision projection, exact
parsimony and uniform count recovery with a positive divisor. The
clause and literal occurrence minima above have the no-auxiliary scope.

## Compact aliased triples

The compact research adapter preserves the same raw assignments and
the two contradiction guards. It changes the block for repeated
underlying variable labels. For a live tape, add the following
block counts and the normalization pin, and take the maximum of the
block and pin widths. Variable and witness counts remain $n$.

| Signed literal pattern | Exact-one $(M,L,k)$ | NAE $(M,L,k)$ |
|---|---:|---:|
| Three occurrences of the same signed literal | $(1,0,0)$ | $(1,0,0)$ |
| Opposite pair and remaining occurrence $c$ | $(1,1,1)$, unit $\neg c$ | $(0,0,0)$ |
| Two identical occurrences $a$ and one on another label $c$ | $(2,2,1)$, units $\neg a,c$ | $(2,4,2)$, one binary clause per polarity |
| Three distinct labels | $(4,9,3)$ | $(2,6,3)$ |

Lean verifies the compact block semantics, exact clause and occurrence
counts, width bound, and both witness maps. In 958 exhaustive small
profiles it reduced the number of literal occurrences in 718 and the
number of clauses in 524. Whole-formula simplification and size
minimization with alternative recodings remain separate obligations.
[Registered route audit](results/triple-routes-lean.json) ·
[Projected width audit](results/triple-width-lean.json) ·
[Compact adapter audit](results/triple-compact-lean.json).
