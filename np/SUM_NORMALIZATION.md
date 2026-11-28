# Partition and Subset Sum normalization

The canonical Lean library proves the actual positive indexed partition-to-
Subset Sum map and a shared output normalizer. The normalizer replaces padded
unsigned fields by their minimum positive widths. When target exceeds the sum
of all weights, it emits the zero-item target-one false instance. Otherwise it
keeps every indexed item, including zero weights and their independent choices.
Production `partition_to_sum` uses this normalizer.

The six modules add 115 audited declarations. Current admission, source hashes,
axioms and implementation checks are recorded by [the canonical verifier](formal/verification.json).
Staged research receipts are historical and add no coverage. None of this
proves whole-grid or unrestricted transformation optimality.

## Exact destination parameters

The source partition has positive indexed weights a, n items and a positive
declared unsigned item width b. Its nonempty witnesses require first bit false;
the empty instance has one witness. Let S=sum(a), tail=a[1:], and
w(x)=max(1,bit_length(x)).

| Source branch | Destination weights B | Destination target U |
|---|---|---:|
| n=0 | [] | 0 |
| n>0 and S odd | [] | 1 |
| n>0, S even and S/2>sum(tail) | [] | 1 |
| otherwise | tail | S/2 |

For every branch, N=len(B), bA=w(max(B,default=0)), bT=w(U), witness bits=N,
and dense integer payload=N*bA+bT. These values, the actual emitted weights
and the indexed-item convention completely specify the ordinary target.
The payload excludes structural/header serialization. The [formula ledger](REDUCTION_FORMULAS.md)
records the full target profile for the registered constructor.

The retained reference has the first, second and last rows, copies source
item field b, and does not resolve overlarge tail targets. The new output is
coordinatewise no larger in (N,bA,bT,payload). Both have proved polynomial
payload bound n*b+n+b. Target field width is at most n+b. For source
(2^127), b=128, the old singleton-tail output has target 2^126 and payload 127;
the new false output has target 1 and payload 1. Source (8,4,4), b=128 emits
(4,4),target8,bA3,bT4,payload 10 instead of 260, with the same single witness.

Generic Subset Sum normalization uses B=[],U=1 if T>sum(a), and B=a,U=T
otherwise, with the same field formulas. It is idempotent. Six zero items at
target zero retain all 64 indexed models and pack to seven payload bits.

## Proof scopes and counting contracts

- [PartitionCore](formal/NPFormal/PartitionCore.lean) proves complement symmetry,
  normalization, ordinary phase/tail bijections and exact counts. Its algebra
  permits nonnegative weights; the actual declared source adapter enforces
  positive partition weights.
- [PartitionSum](formal/NPFormal/PartitionSum.lean) proves the retained reference
  constructor, source field validation, both ordinary witness inverses, complete
  vectors, minimum target field and polynomial bit bounds.
- [UnsignedFields](formal/NPFormal/UnsignedFields.lean) proves common-field fit,
  minimum positive width, maximum-value and append formulas.
- [SumNormalize](formal/NPFormal/SumNormalize.lean) and
  [SumResolve](formal/NPFormal/SumResolve.lean) prove exact normalization maps,
  counts, field minima, relative size bounds, certified false resolution and
  idempotence. The resolved false instance has minimum
  (N,bA,bT,payload)=(0,1,1,1) among all valid Subset Sum instances in this format.
  On feasible outputs, field minimality holds for the emitted values and item
  list; it does not exclude a different reduction or decoder.
- [PartitionPacked](formal/NPFormal/PartitionPacked.lean) composes those shared
  maps, proving the actual default's two ordinary inverse laws, counts, fields,
  vectors, reference dominance and polynomial payload bound.

Decision correctness follows from each exact witness bijection. No larger
count-changing default is introduced. For a nonempty partition, the explicit
phase bijection is normalized models x Bool <-> raw oriented models, so
raw_count=2*normalized_count. The empty factor is one. Thus the registered
normalized partition source is parsimonious, while recovering a raw source
count from this direction multiplies target count by q, rather than dividing
it. The inverse normalization direction divides raw counts by q. These
conventions are checked separately and never relabelled as the same witness
domain. No new strict smaller reduction is claimed here.

## Reproducible implementation checks

[The shared case builder](testing/sum_normalization.py) has 706 source profiles:
680 valid and 26 invalid. [The typed fixture](formal/SumNormalizationFixtures.lean)
executes the actual Lean codecs for 424 reference and 424 packed partition
profiles, and 256 packed Subset Sum profiles. Independent Python arithmetic,
native models, the production constructor and [the checker](formal/check_sum_normalization.py)
validate all 21,285 source and 6,712 target worlds, 1,250 ordinary inverse pairs
in each direction, 1,604 phase inverse pairs in each direction, and 23 rejected
corruptions. The library includes empty/odd/even cases, singleton infeasibility,
zero free choices, repeated weights, padded fields, malformed types/widths and
wide boundaries through 128 bits.

There are 137 strict payload improvements, including 46 on satisfiable inputs.
The raw orientation controls give 376 positive strict-count comparisons across
the two partition constructors, with empty factor-one exceptions checked.
All small worlds are enumerated; these checks supplement arbitrary-size Lean
proofs. Rebuild with `python np/tools/build_sum_normalization_fixtures.py` and
run `python np/formal/verify.py`. The verifier uses serial pinned-toolchain
builds and a process-tree cap of at most 2 GB.

The forward binary-tag Subset Sum-to-positive-partition map still needs its
complete constructor, codec and field refinement. Its separately proved
superincreasing minimum is [research evidence](research/partition_tags/README.md).
Machine runtime, native solver refinement, remaining numeric adapters and
complete k=50 optimality/formal closure remain open. These are standard
normalization/field-packing ideas; novelty is unestablished.
