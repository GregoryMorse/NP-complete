# Base subset-to-ILP maps: exact counts and compact boundaries

The three base maps convert vertex cover, independent set and clique directly
to Boolean ILP. Use `encoding='identity'` for this compact reference. Their ordinary target predicate evaluates the emitted
integer matrix. Lean proves both witness inverse laws, exact finite counts,
every destination parameter below, and simultaneous size dominance over the
literal row reference. These results do not establish general row optimality.

The current registered V03/V03U maps apply variable complementation while
emitting their rows. Their formulas, retained tradeoffs and additional proofs
are in [SUBSET_POLARITY.md](SUBSET_POLARITY.md). The coordinatewise dominance
theorem in this document concerns the identity-row compact base; the current
payload default has a proved dense-payload bound and may use a larger RHS field.

## Domain and rows

The source has n labelled vertices, m unordered nonloop edges and signed
integer threshold k. Cover means a cover of size at most k; independent set
and clique mean size at least k. Set P=n(n-1)/2 and q=m for cover/independent
set, or q=P-m for clique. Thus clique uses nonedges as conflict pairs.

For each conflict pair {u,v}, emit -x_u-x_v<=-1 for cover, or x_u+x_v<=1
otherwise. The cardinality row is sum(x)<=k for cover, or -sum(x)<=-k
otherwise. Variables are Boolean, and all declared variables contribute to
the counted witness, including unused ones. Empty rows are actual inequalities.

The `compact=False` reference always retains the cardinality row. It is
available for checking and comparison, with identity witness maps, but has
no separate registry entry because the default below never costs more.

## Compact case priority

Apply these cases in order:

1. Cover with k<0, or another kind with k>n: emit the constant false ILP.
2. Cover with k=0, or another kind with k=n: cardinality forces one Boolean
   vector (all false for cover, all true otherwise). If q>0 it violates an
   edge row, so emit false; if q=0 emit the constant true ILP and reconstruct
   that unique source vector when decoding.
3. Otherwise emit the conflict rows, retaining the cardinality row only if
   k<n for cover or k>0 for the other kinds.

False is N=0 with one empty row and RHS -1. True is N=0 with no rows.
Their model counts are zero and one respectively. No extra division tag is
needed: every form is a pure witness bijection. Decision and uniform factor
one follow from that same proof. No smaller distinct nonparsimonious form
is asserted here.

The empty source universe follows these same cases. Constructors resolve
the first two cases before enumerating conflict pairs or allocating source
witnesses. Unique source reconstruction is lazy; producing an n-bit decoded
witness still requires its output space. Universe order n is explicit in
the input model; these claims do not assert a Turing-machine runtime bound
for a succinct graph representation.

## Complete destination vector

Widths are positive two's-complement widths: s(z) is the least b>=1 with
-2^(b-1)<=z<2^(b-1). A common field is the maximum of the widths of its
actual values, with minimum one even for an empty list. Let A be 1 when the
cardinality row is retained and 0 otherwise. In the ordinary row case:

| Coordinate | Exact value |
|---|---|
| Variables N | n |
| Constraints M | q+A |
| Nonzeros | 2q+An |
| Coefficient width b_A | 2 iff (cover and A=1 and n>0) or (not cover and q>0); otherwise 1 |
| RHS width b_R | max(2 if not cover and q>0 else 1, s(k if cover else -k) if A=1 else 1) |
| Dense integer payload | NM b_A + M b_R |
| Witness bits | N |

The reference always has A=1, including impossible and vacuous thresholds.
True has vector (N,M,nonzeros,b_A,b_R,payload,witness_bits)=(0,0,0,1,1,0,0).
False has (0,1,0,1,1,1,0). Payload counts dense matrix/RHS fields, excluding
headers; sparse serialization is a separate format.

`SubsetILPBounds.output_parameters` proves the complete piecewise vector.
`compact_dominance` proves the compact form is no larger than the reference
in every listed size coordinate, for all signed k and graph orders.

## Optimality scope

Every valid Boolean ILP in this format has nonnegative dimensions and positive
field widths. The constant true instance attains all coordinate lower bounds.
An unsatisfiable target must have at least one row: a row-free ILP always has
the all-false assignment, including at N=0. Hence it also needs at least one
RHS payload bit. The constant false instance attains these lower bounds.
These are target-format minima for the classified constant regimes, with
matching constructions, and apply regardless of a competitor's count contract.

For nonconstant rows, common field widths are minimal for the emitted integer
data. A generic sublist theorem proves cost monotonicity under row deletion;
it does not prove deletion preserves models. The separate cardinality theorem
supplies that semantic argument precisely at vacuous bounds. A positive
counterexample shows that deleting a nonvacuous row changes count one to two.

General constraint/variable minima, alternative Boolean codecs (including
variable complementation), sparse formats, cross-row simplification and
unrestricted polynomial reductions remain open. The regular matrices are
baselines for further work, not certified optimal encodings of every instance.

## Reusable proofs and implementation

- [Integer sums](formal/NPFormal/IntegerSums.lean),
  [unordered constraints](formal/NPFormal/UnorderedConstraints.lean) and
  [signed fields](formal/NPFormal/SignedFields.lean) prove actual integer
  dot products, pair support with explicit distinctness/nonzero premises,
  and common-field folds/minima.
- [Finite resolution](formal/NPFormal/FiniteResolution.lean) constructs
  ordinary witness equivalences from explicit emptiness/uniqueness proofs.
- [Binary ILP](formal/NPFormal/BinaryILP.lean) and
  [ILP costs](formal/NPFormal/ILPCosts.lean) define ordinary semantics,
  constant format minima and cost monotonicity.
- [Subset rows](formal/NPFormal/SubsetRows.lean),
  [boundary kernels](formal/NPFormal/SubsetKernels.lean),
  [witness maps](formal/NPFormal/SubsetILP.lean),
  [row bounds](formal/NPFormal/SubsetRowBounds.lean) and
  [complete bounds](formal/NPFormal/SubsetILPBounds.lean) close the adapters.
- Python separates the allocation-free [case policy](encodings/subset_policy.py)
  from the [direct constructor](transforms/subset_ilp.py), shared by all three
  source kinds. [Executable formulas](classic_sizes.py) predict the same vector.

## Validation

The independent [Lean fixtures](formal/ILPFixtures.lean) and
[Python checker](formal/check_subset_ilp.py) cover 6,822 compact/reference
profiles: all graphs through order four plus larger boundary profiles,
signed thresholds, complete source and target Boolean inventories and both
ordinary inverse maps. They compare 115,584 source and 93,943 target valuations,
with 28,496 models in each domain. There are 3,752 positive and 3,070 negative
profiles. Compact output is strictly smaller in 2,700 profiles, including
1,327 positive ones.

A further 289 independent ordinary ILP profiles supply 1,043 valuations:
small signed rows, empty/repeated/contradictory rows, free variables, and
coefficients reaching 128 bits. Three sparse-row premise controls check
duplicate indices, aliased endpoints and zero coefficients. Fifteen deliberate
fixture corruptions must be rejected, including missing target worlds,
wrong coefficients/widths and broken canonical reconstruction.

Five [Python regressions](tests/test_subset_ilp.py) exhaust both forms on
graphs through order four across signed boundary thresholds, compare native
ILP counts and complete model sets, verify both inverse laws and all cost
coordinates, and check large arithmetic boundaries without enumeration.
They also check lazy constant construction at declared order 2^128 and
free-variable counts through 2^257. The [integrated Lean report](formal/verification.json)
and [runtime report](results/verification.json) record source hashes and
their actual completed checks. Finite refinement evidence does not prove the
Python interpreter or its mutable native search implementation.
