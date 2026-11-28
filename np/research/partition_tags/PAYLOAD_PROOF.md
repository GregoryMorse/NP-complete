# Payload minima for the isolated three-free-bit source

The Lean proof develops these bounds with arbitrary positive integer
coefficients and the stated dense encoding. Canonical admission follows the
main verification receipt.
Run `python np/research/partition_tags/payload_certificate.py`. Its certificate
uses full assignment enumeration to construct tables and independent generating
functions to check them. Eight deliberately corrupted certificates must fail.
The generic reduction of the unbounded domain to those tables is given below.
Mathematical priority is unestablished. These statements concern one fixed
eight-witness source and an explicit target format, not arbitrary reductions.

The format has N indexed positive integer weights, a positive common unsigned
field b with every weight strictly below 2^b, and dense payload N*b. Raw witnesses
are subsets selecting half the total weight. Normalized witnesses additionally
exclude the first item; the empty target has one witness in either convention.
For N>0 complementation is a fixed-point-free involution of raw witnesses, so
the raw count is twice the normalized count. No restriction on the witness
decoder, coefficient magnitude or dimension is imposed beyond this format.

| Target/count contract | Minimum payload | Attaining weights | Count/factor |
|---|---:|---|---|
| Normalized, pure | 14 | (1,1,2,2,2,3,3), b=2 | 8 / 1 |
| Normalized, positive uniform, factor one allowed | 14 | same | 8 / 1 |
| Raw, pure | 10 | (1,1,1,1,2), b=2 | 8 / 1 |
| Raw, positive uniform, factor one allowed | 10 | same | 8 / 1 |
| Raw, strictly greater positive uniform factor | 14 | (1,1,2,2,2,3,3), b=2 | 16 / 2 |
| Normalized, strictly greater positive uniform factor | 16 | (1,1,2,2,3,3,3,3), b=2 | 16 / 2 |
| Decision only | 0 | empty target, b=1 | 1; no counting contract |

The table minimizes payload alone; it is not the complete N/b Pareto frontier.

## A reusable small antichain bound

Equal-sum subsets of positive weights form an antichain: strict inclusion
strictly increases the sum. The four-coordinate Boolean cube has a cover by six
increasing chains. In little-endian mask order, the chain labels are
`[0,0,1,0,2,2,1,0,3,3,4,3,5,2,1,0]`.
The certificate checks that every mask is assigned and every pair in each chain
is comparable. Hence any antichain in at most four coordinates has size at most
six; embed a smaller cube by appending false coordinates. This is also the
argument already kernel checked in `SpernerFour.count_le_six`.

Consequently a nonempty normalized Partition with at least eight models needs
N>=6: remove its fixed false first coordinate and apply the bound to N-1<=4.
The empty instance has one model and cannot be an exception. A raw Partition
with eight models needs N>=5 by applying the same bound to all its coordinates.
Odd total weight causes zero models, so it cannot invalidate either argument.

## Normalized payload 14

Suppose the normalized count is 8*q for an integer q>0 and N*b<14. The preceding
bound gives N>=6. If b>=3 the payload is at least18, impossible. If b=2 then
N=6 and every weight is 1,2 or3. All 3^6=729 ordered vectors are checked; their
normalized-count spectrum is **{0,3,4,5,6,7,10}**. None is a positive multiple
of eight. This is exhaustive for the derived field/dimension bound, rather
than an arbitrarily chosen search cutoff.

If b=1 every weight is one, and 6<=N<=13. The normalized counts in order are
**10,0,35,0,126,0,462,0**. For even N this is the binomial count choosing N/2
positions among the N-1 unfixed items; odd N has no balanced subset. The
certificate independently enumerates and dynamically counts these finite
instances. None is a positive multiple of eight. Thus N*b>=14, and the direct
seven-item codec attains the bound with factor one.

## Raw pure payload 10

Eight raw models require N>=5. If N*b<10, b>=2 is impossible; hence b=1 and
5<=N<=9. The raw all-unit counts are **0,20,0,70,0**, never eight. Thus payload
at least10 is necessary. The five-item weights (1,1,1,1,2) have total6. There
are four ways to choose weight2 plus one unit, and four ways to choose three
units. `encode_three` and `decode_three` give the actual eight-witness bijection,
checked on all 32 target worlds. This is a raw orientation convention; fixing
the first bit would leave only four models and change the theorem.

For any raw positive uniform factor q, either q=1 and this lower bound applies,
or q>=2 and the stronger next bound applies. The factor-one construction
therefore also attains the minimum when all positive factors are allowed.

## Raw strict-division payload 14

A raw count 8*q with integer q>=2 has normalized count 4*q>=8, giving N>=6.
Under payload<14 the same complete cases apply. The six-item two-bit spectrum
and the all-unit counts above contain **no value at least eight divisible by
four**. Hence such a strict target needs payload at least14. The seven-item
target has sixteen raw models. Encode a source witness by its normalized
seven-bit image and optionally complement every bit according to a phase tag.
The first bit recovers that tag; undo it and run the normalized decoder. Both
inverse laws are checked and division by two recovers the eight source models.

## Normalized strict-division payload 16

A normalized count 8*q with q>=2 is at least16. The same antichain argument
forces N>=6. Under payload<16, b>=3 is impossible, b=2 permits N=6 or7, and
b=1 permits only 6<=N<=15. The complete ordered two-bit tables have maxima10
and15 respectively: 729 six-item and 2,187 seven-item profiles. The unit
instances through N=13 were excluded above; N=14 gives1,716 and N=15 gives0.
Neither is a positive multiple of eight. Hence payload at least16 is necessary.

The eight-item weights (1,1,2,2,3,3,3,3) have total18 and sixteen normalized
models. A fixed codebook maps the three source bits plus one phase tag to masks
`[54,58,86,90,102,106,112,150,154,166,170,176,198,202,208,224]`.
Both code inverses and all 256 target worlds are checked. The tag is an
independent counting coordinate in this codebook, rather than the raw
complementary orientation. Division by two recovers the source count. This
strict point is larger than the pure14 point and is kept as an unregistered
reference for the compulsory strict contract, following the frontier policy.

The decision-only source is always satisfiable, so the empty true target
attains the nonnegative lower bound zero. It deliberately has no count-recovery
contract. These distinctions show why one optimum cannot cover every counting
convention merely by changing a report label.

## Lean proof

`SubsetCoefficients` proves that the indexed coefficient recurrence computes
ordinary subset counts, and preserves counts under permutations.
`PartitionPayloadSpectrum` verifies 28 six-item and 36 seven-item grouped
profiles, covering every ordering by that permutation theorem. It uses the
all-arity binomial recurrence for the unit cases.
`PartitionPayloadBounds` derives the complete finite ranges from the payload
budget and proves all four counting minima. `PartitionPayloadAttainment`
checks the actual codecs and connects the normalized bound to the registered
free-three branch even with padded source fields. The canonical fixture compares
all 64 grouped counts, 16 unit profiles and 544 target worlds against Python.
[Lean proofs](../../formal/NPFormal/Numeric/PartitionPayloadAttainment.lean) ·
[Canonical receipt](../../formal/verification.json)
