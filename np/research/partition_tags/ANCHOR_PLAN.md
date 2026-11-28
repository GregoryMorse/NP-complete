# Forward partition proof and efficiency review

Canonical promotion update: the mathematical modules described here are now in
`formal/NPFormal/Numeric`, with explicit axiom audits and complete typed replays
in the standard verifier. [Current scope](../../PARTITION_FORWARD.md) and the
[main receipt](../../formal/verification.json) determine admission. Earlier
staging manifests pin the preceding main receipt and remain historical
provenance; their counts are included in the canonical total, never added again.
The registered policy is now integrated, with current admission governed by the main receipt. Historical narrative follows.

**Status:** separately kernel-checked research, 79 declarations: AnchorCore 20,
AnchorPartition 26 and SingleAnchor 33. Canonical admission remains separate;
these declarations add nothing to the main 3,508-declaration receipt. Current
proof/native hashes and standard-axiom logs are in AnchorCore.json,
AnchorPartition.json, SingleAnchor.json and anchor_native_verification.json.
The canonical reverse map is [documented separately](../../SUM_NORMALIZATION.md).

## Exact constructions and scopes

The actual source is indexed positive Subset Sum with declared positive item
and target widths. Let S=sum(a), n=len(a), M=max(a,default=0), and
w(x)=max(1,bit_length(x)).

| Construction | Target weights | N | Common item bits | Integer payload |
|---|---|---:|---:|---:|
| Reference, T<=S | [S+1-T,T+1]+a | n+2 | w(max(M,S+1-T,T+1)) | N*bits |
| Certified false, T>S | [1] | 1 | 1 | 1 |
| Single, T<=S and S!=2T | [abs(S-2T)]+a | n+1 | w(max(M,abs(S-2T))) | N*bits |
| Empty true shortcut | [] | 0 | 1 | 0 |

All targets are positive indexed partitions with first bit false when
nonempty and one empty witness. The two-anchor reference encodes false,true
then complements source bits. Single-anchor encoding prepends false and
keeps source bits when S<2T, complementing them when 2T<S. The empty shortcut
maps the unique empty witness to itself. All ordinary inverse laws, exact
counts and minimum actual fields are proved. The reference has polynomial
payload bound (n+2)*(n+b_a+1). The false and empty true formats have global
minimum coordinates within this declared partition format.

The one-anchor construction is known prior art: [Toronto CSC373, Tutorial 6,
Q3](https://www.cs.toronto.edu/~deepkush/teaching/373s22/hwk/tutorial6-solutions.pdf)
(P115). Our indexed codec, exact/raw count, field and size claims have their
own checked proofs. Its unbalanced payload is strictly below the two-anchor
reference's. At S=2T the single anchor would be zero, outside the positive
format. Omitting it quotients complementary witnesses on a nonempty input.
The kernel also proves that a single positive anchor with the original tail
and identity/complement codec cannot represent any balanced source witness.
In the unbalanced case that codec uniquely forces the anchor value. These
statements do not cover arbitrary encodings, alternate codecs or zero-model
constant simplifications.

For arbitrary positive shift c, AnchorCore proves the forced-marker template
[S+c-T,T+c]+a. Shift one minimizes the anchors/fields within that template;
this is not a full forward-transform optimum. A zero shift has an explicit
spurious model: source (2),target1 is false while output (1,1,2) is true.

Raw nonempty target orientation has a proved factor-two phase bijection and
count recovery by division. The optimized empty shortcut instead has factor
one. The reference empty source still emits a nonempty target and factor two.
These distinct branches and witness domains are checked explicitly.

## Complete small implementation replay

The 1,227-source library has 1,212 valid and 15 invalid cases. It executes 2,207
valid typed maps: 1,212 reference, 991 single (487 complement and 504 identity)
and 4 empty shortcuts. Independent arithmetic/native models compare all 28,816
source and 82,452 target worlds and 3,152 ordinary inverse pairs in each
direction. There are 6,296 explicit nonempty Bool-phase inverse pairs in each
direction, plus 4 empty raw identity controls; the receipt's phase_inverses
field counts all 6,300 raw recovery pairs. The 1,844 positive nonempty raw
controls strictly double; 359 zero profiles remain zero; empty shortcuts
retain one model. All 24 inverse/field/count/type/coverage corruptions fail.
Every intended (case,route) pair must occur exactly once, preventing a second
reference record from replacing the single-anchor test. Saved examples
retain both single-anchor orientations.

The replay audits all 79 declarations, scans proof escapes, rebuilds modules,
validates the current canonical parent and regenerates the source library.
It uses a 1.3 GB process-tree cap and has measured peak below that cap. Run
`python np/tmp/anchor_native.py`; this is a retained first-party staging driver.
Promotion should move its case/check helpers beside canonical numeric fixtures
and share the existing phase JSON fixture helper.

## Remaining promotion gates

The registered forward constructor still uses its existing two anchors and
ternary zero-item tags. These research constructions do not change production.
The paired binary-tag expansion/layout now has separately checked structural
inverse, actual SumInstance, field and polynomial-payload proofs in ZeroLayout,
ZeroWeights, ZeroSound, ZeroStats, SumFields, ZeroSum and ZeroBounds. The tighter
base max(T,S-T)+1 is used. Its implementation replay and total-portfolio
promotion are tracked in [the zero-item proof guide](ZERO_ITEMS.md), followed
by one canonical regression wave. These research declarations do not inflate
the canonical count.

For expanded positive weights of mass V=S+2H and target U=T+H,
V-2U=S-2T, so the single-anchor branch can carry through that expansion.
The [balanced unit-marker construction](BALANCED_MARKERS.md) now has universal
ordinary codec/count/field proofs and complete small typed replay. GCD scaling
and certified arithmetic gaps should still be reviewed before declaring a
balanced fallback efficient in general. Unrestricted transforms, runtime, native solver
refinement and the complete k=50 closure remain open. Mathematical and
formalization novelty are unestablished.
