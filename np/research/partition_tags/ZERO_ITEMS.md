# Parsimonious positive expansion of zero-weight items

Canonical promotion update: the mathematical modules described here are now in
`formal/NPFormal/Numeric`, with explicit axiom audits and complete typed replays
in the standard verifier. [Current scope](../../PARTITION_FORWARD.md) and the
[main receipt](../../formal/verification.json) determine admission. Earlier
staging manifests pin the preceding main receipt and remain historical
provenance; their counts are included in the canonical total, never added again.
The registered policy is now integrated, with current admission governed by the main receipt. Historical narrative follows.

Research staging, 2026-11-14. Production is unchanged. The shared canonical
receipt still has 3,508 declarations; this proof family is separately checked.
No unrestricted transform minimum or mathematical novelty is asserted.

Let indexed nonnegative Subset Sum have n items a, target T, total S, maximum
M (zero for an empty list), and z zero items. Define

```
R = max(T, max(0, S-T))
C = R+1
H = C*(2^z-1)
```

Keep every positive item in its original order. Replace the j-th zero item
(j starts at zero) with two copies of C*2^j. The new target is U=T+H. A source
zero bit b maps to (b,not b); a positive item retains its bit. The decoder
takes the first bit from each pair. No source choice is erased.

The complete output vector is

| Coordinate | Exact value |
|---|---|
| Item count | n+z |
| Total | S+2H |
| Target | T+H |
| Maximum coefficient | max(M, 0 if z=0 else C*2^(z-1)) |
| Common unsigned field | w(maximum coefficient) |
| Target unsigned field | w(T+H) |
| Dense integer payload | (n+z)*item_field+target_field |
| Witness bits | n+z |

Here w(x)=max(1,bit_length(x)). Both fields are the smallest positive legal
fields for the actual emitted values. Indexed repeated items and original
zero bits remain distinct, including all-zero and empty sources.

ZeroLayout represents the structural layout once, proves dimension and
ordinary inverse reconstruction, and records signed pair defects. ZeroWeights
proves exact mass/weight decomposition and computes the layout from arbitrary
source items. ZeroSound applies arbitrary-length signed noncancellation: every
pair defect is zero, then the decoded source sum equals T. ZeroStats proves
the actual zero count and maximum coefficient. SumFields provides a reusable
minimal-field SumInstance constructor. ZeroSum assembles the actual positive
instance, its bijection and exact count law. ZeroBounds proves polynomial
encoded size without requiring positive original coefficients.

With K=n+b_a+b_T, output item/target fields are at most K+z+1 and K+z.
The payload is at most

```
(n+z)*(K+z+1)+(K+z)
<= (2*n)*(2*n+b_a+b_T+1)+(2*n+b_a+b_T).
```

There are 87 audited declarations in those seven modules (20,11,13,8,7,18,10).
The inductive layout and its constructors are also kernel type-checked; the
staged audit's declaration count lists functional/structure declarations,
rather than counting generated inductive recursors separately. Standard
allowed axioms only; no proof placeholders or native proof bypasses.

## Precise optimality scope

Every source selected sum lies in [0,S], so its residual from T lies in
[-R,R]. Testing the all-false and all-true source worlds proves R is the least
symmetric bound covering every source world. Among positive integer tag
sequences whose next tag exceeds R plus the sum of all preceding tags,
C*2^j is pointwise minimal. This does not exclude instance-specific gaps,
different witness codecs, fewer-item encodings or other nonlocal constructs.

When T<=S, C<=S+1. Thus every expanded item and its target are no larger than
the S+1 binary-tag reference. Smaller numeric coordinates do not by themselves
prove that every downstream circuit/CNF cost is smaller; downstream contexts
must be compared on their actual parameters.

ZeroDominance proves the universal admissible-base witness/field/payload
comparison. PartitionForward and ForwardCosts supply the exact total portfolio
and its polynomial payload; PartitionOrientation supplies actual finite-tag raw
codecs. CountedSpan gives general two-sided count recovery and composition.
All are included in verification_status.json with current source hashes.

The completed zero_native_verification.json covers 838 profiles: 823 valid and
15 invalid, 3,258 typed maps, 46,130 source worlds and 443,200 target worlds.
Both ordinary inverse directions have 8,496 pairs; raw recovery has 12,742
pairs per direction, including empty identity cases. All 27 corruptions fail.
The total portfolio has 625 strict legacy-payload savings. Even keeping the
two-anchor layout gives 85 strict savings, 81 on positive sources. Empty,
all-zero, repeated, padded and 128-bit inputs are included. The replay took
69.024 seconds with peak commit 1,319,415,808 bytes under its 1.6 GB cap.

The replay driver is `python np/tmp/zero_native.py`. It streams actual Lean
zero-expansion codecs and their compositions with reference, single-anchor
and balanced-marker partition maps; arithmetic/native oracles check every
small source/target world, both inverse directions and explicit raw factor-two
phase witnesses. CachedNumeric materializes finite coefficient arrays inside
records; NumericTable proves pointwise equality and CachedNumeric proves
ordinary/count refinement. MaskColumns proves the direct-mask enumeration has
exactly the canonical count. These change the replay backend, not its worlds
or predicates. Initial large-case timeout attempts are retained as historical
failed evidence and are superseded by the successful source-pinned replay.
Pure expansion is exact;
raw oriented partition counts are recovered by division by two on nonempty
targets, with strict positive-count and zero-count controls. Promotion,
GCD-normalized alternatives, a complete portfolio and novelty review remain
separate obligations.
