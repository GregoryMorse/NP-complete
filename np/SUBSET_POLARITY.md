# Boolean ILP polarity: exact counts, fields and scoped optima

The registered V03 maps now complement selected variables while emitting the
integer rows directly. V03 uses `encoding='payload'`; V03U uses
`encoding='unit-rhs'`. Each of vertex cover, independent set and clique has
both forms. All six are pure witness bijections. The extra form remains for
a smaller RHS field where that trades against the coefficient field.

The [identity-row construction](SUBSET_ILP.md) is retained through
`encoding='identity'`, and `compact=False` retains the literal row reference.
Both references are unregistered. They support comparison and proof reuse.
The registered defaults now use the [checked greedy selector](CHECKED_MASKS.md).
`mask_strategy='prefix'` retains the prefix reference described below.

## Ordinary variable complementation

For any Boolean ILP A x <= b and Boolean mask t, substitute

```text
x_i = t_i + (1-2*t_i)*y_i
A'_ji = (1-2*t_i)*A_ji
b'_j = b_j - sum_i A_ji*t_i
```

The witness map is XOR with t in both directions. Every ordinary target
solution decodes, including free variables. N, M and the number of nonzeros
are unchanged. The output uses minimum positive signed fields for its actual
integer data. Empty, repeated, contradictory and zero rows remain real rows.
The generic [BooleanSwitch](formal/NPFormal/BooleanSwitch.lean) proofs apply
to arbitrary integer coefficients and every mask, rather than one gadget size.

## Source parameters and chosen masks

Let n be the vertex count, m the number of unordered nonloop edges and k the
signed bound. Vertex cover uses size at most k; the other two use size at
least k. Put q=m for cover/independent set, or q=n(n-1)/2-m for clique.
Conflict pairs are edges for the first two kinds and nonedges for clique.

The compact false/unique cases and vacuous-cardinality removal are exactly
the [base cases](SUBSET_ILP.md#compact-case-priority). Otherwise A indicates
whether the cardinality row remains. If A=1, the unresolved cases satisfy
0<k<n. Put d=n-k for cover, or d=k otherwise.

The reference policy flips a prefix of T vertices:

| Unresolved row case | Payload mode T | Unit-RHS mode T |
|---|---|---|
| A=0, noncover with q>0 | n | n |
| Other A=0 cases | 0 | 0 |
| A=1 and q>0 | k | k |
| A=1, q=0, d=1 | n for cover, otherwise 0 | Same |
| A=1, q=0, d>=2 | n for cover, otherwise 0 | k |

Resolved cases use T=0 and a zero-variable target. The identity/literal
references use T=0. The prefix is deterministic and polynomial to construct;
it is not a general algorithm for finding the best mask.
The checked default may replace that prefix with a better k-element mask in
the A=1,q>0 case; all other cases retain this table. Selected cardinality T is
unchanged by an accepted proposal.

The direct constructor computes each complemented edge coefficient and RHS
from its endpoints. It does not allocate an intermediate matrix. Dense row
emission costs O(1+n(q+A)) operations after conflict enumeration; graph scanning,
signed-bound comparisons and formula statistics are additional preprocessing.
The declared vertex universe is explicit. A formal machine-time refinement
and succinct-universe complexity claims remain outside these proofs.

## Complete closed destination vector

Let q11 count conflicts wholly inside the actual selected mask and q00 count
conflicts wholly outside it. For clique these are choose(T,2) minus the source
edges inside, and choose(n-T,2) minus the source edges outside. For the other
kinds they are the corresponding source-edge counts. These statistics can be
computed from the source graph without constructing an ILP.

Write s(z) for the least positive two's-complement field width of z. In an
ordinary row case:

| Coordinate | Exact value |
|---|---|
| N | n |
| M | q+A |
| Nonzeros | 2q+An |
| Coefficient width b_A | 2 iff a positive coefficient occurs, otherwise 1 |
| Positive cardinal coefficient | A=1 and (T<n for cover, T>0 otherwise) |
| Positive edge coefficient | q>q00 for cover, q>q11 otherwise |
| Edge RHS field | 2 iff q11>0 for cover or q00>0 otherwise; else 1 |
| Cardinal RHS | k-T for cover, T-k otherwise |
| RHS width b_R | max(edge RHS field, s(cardinal RHS) if A=1 else 1) |
| Dense integer payload | NM b_A + M b_R |
| Witness bits | N |

Constant true has (N,M,nonzeros,b_A,b_R,payload,witness_bits)=(0,0,0,1,1,0,0);
constant false has (0,1,0,1,1,1,0). Empty fields still have declared width one.
Payload excludes headers; sparse serialization is a separate format.

[SubsetFieldWidths](formal/NPFormal/SubsetFieldWidths.lean) proves the general
formulas for arbitrary masks, with selected cardinality replacing T.
[SubsetPolarityBounds](formal/NPFormal/SubsetPolarityBounds.lean) proves the
complete piecewise vector for the actual selectors. The formal formula uses
min(prefix size,n), and the unresolved selector cases choose 0, k or n.
[Executable formulas](classic_sizes.py) record the same source statistics.

Equal n,m,k and equal solution counts do not fix the RHS width. For example,
cover on three vertices at k=2 has count five with either single edge {0,1}
or {0,2}. The prefix {0,1} produces b_R=2 or 1 respectively, with payload
16 or 14 bits.

## Proved optimality classes

All minima below quantify over every variable mask and minimum repacking of
the specified fixed integer rows. N, the row set and witness interpretation
are retained. Different matrices, rank codecs, row/variable deletion, sparse
formats and unrestricted reductions are separate competitors.

With a retained cardinality row and at least one conflict, b_A=2 for every
mask. A balanced k-element mask gives b_R<=2. A one-bit RHS is possible
precisely when the conflict graph has an independent set of size k for cover
rows, or a vertex cover of size k for noncover rows. For an individual mask,
the cover condition is independence and |t| in {k,k+1}; the noncover condition
is vertex cover and |t| in {k-1,k}. Constructive shrinking/extending proves
the exact-size existence equivalence.

Any one-bit mask attains all cost-coordinate minima in this class. If there
is no such graph witness, the balanced prefix attains the matching two-bit
minimum and minimum dense payload. The prefix can miss an existing better
mask. Cover on edge {0,1}, n=3,k=2 gives payload 16 with prefix {0,1}, while
mask {0,2} gives 14. Both preserve the same five ordinary source solutions.
The [graph criterion and bounds](formal/NPFormal/SubsetSwitch.lean) are proved
for arbitrary sizes; they do not supply a polynomial optimal-mask finder.

With no conflicts and 0<k<n, the complete field frontier is:

- d=1: only (b_A,b_R)=(1,1); both registered modes coincide.
- d>=2: (1,s(-d)) and (2,1), attained by the payload and unit-RHS forms.

Every mask is dominated by one of these candidates. Both frontier candidates
are Pareto minimal when d>=2. The all-negative candidate has minimum dense
payload n+s(-d), strictly below the balanced candidate's 2n+1. For n=5,
cover k=1 or independent set k=4 has count six: payload mode uses fields
(1,3), eight payload bits; unit-RHS mode uses (2,1), eleven bits. Each form
serves a distinct field-size constraint.

[CardinalityPolarity](formal/NPFormal/CardinalityPolarity.lean) proves coverage,
minimality, incomparability, collapse and the payload minimum. When cardinality
is vacuous, the negative-edge form has both fields one bit and attains the
fixed-row class minimum. The constant regimes retain their global target-format
minima from the base construction.

[SubsetPolaritySelection](formal/NPFormal/SubsetPolaritySelection.lean) proves
the prefix reference bounds. [SubsetChecked](formal/NPFormal/SubsetChecked.lean)
proves the registered improvement dominates that reference. Default dense payload never exceeds
the compact identity or literal references. Its RHS field can grow in exchange
for a smaller coefficient field. Unit-RHS mode has coefficient and RHS fields
at most two bits for every source, including all signed boundary cases.
These are factor-one results; no separate strict-division optimum is inferred.

## Counted validation

The [fixture generator](formal/PolarityFixtures.lean) and
[independent checker](formal/check_polarity.py) compare actual matrices,
source statistics, minimum fields, complete ordinary model inventories and
both typed witness inverses. The registered records are frozen once per replay;
their constructor options, count contracts and parameter formulas are checked.

- 6,822 construction profiles: 115,584 source and 72,302 target valuations,
  28,496 models/inverse reconstructions in each domain, 3,752 positive profiles
  and 3,070 negative profiles. Default payload strictly improves the old compact
  reference in 1,345 profiles, including 1,190 positive ones. Eighteen source
  profiles have incomparable payload/unit field vectors.
- 1,043 generic signed-ILP/mask profiles: 4,051 source and 4,051 target worlds,
  including both inverses for all 2,270 accepted models, wide coefficients,
  free bits and zero/repeated/contradictory rows.
- 1,539 graph profiles: every one of 22,809 masks, 22,809 source and 353,817
  target valuations, 91,500 target models, complete finite field frontiers,
  and 147 positive cases where the prefix misses a better mask; the checked
  default fixes all of these small cases. A larger positive greedy failure
  remains in the portable library.
- All 30 deliberate corruptions must be rejected. They include broken shifts,
  signs, encoders/decoders, missing worlds/masks, forged minima and a false
  claim that the prefix is optimal.

Seven [Python tests](tests/test_ilp_polarity.py) additionally exhaust small
signed rows and graphs, cardinality-only masks through eight variables, large
counts and wide bounds. Seven additional [checked-mask tests](tests/test_checked_masks.py)
cover certificates, lazy bounds and a positive greedy failure. Fifteen
[portable counted cases](fixtures/ilp_polarity.json)
are regenerated by [this tool](tools/add_polarity_fixtures.py). All six primitives
have a positive same-source count-six example with both distinct field forms.
The [Lean report](formal/verification.json) and [runtime report](results/verification.json)
record the completed checks and exact source hashes. Python refinement evidence
is finite; the Python interpreter is not formally verified.

The affine substitution and underlying graph/cardinality facts are elementary.
Mathematical novelty is not claimed. The reusable proof/implementation work is
recorded under RR006 in [RESEARCH_RESULTS.md](RESEARCH_RESULTS.md); comparison
with prior formal libraries remains open. Solver speedups have not been inferred
from smaller serialized fields. Full k=50 closure continues separately.
