# Balanced unit-marker candidates

Canonical promotion update: the mathematical modules described here are now in
`formal/NPFormal/Numeric`, with explicit axiom audits and complete typed replays
in the standard verifier. [Current scope](../../PARTITION_FORWARD.md) and the
[main receipt](../../formal/verification.json) determine admission. Earlier
staging manifests pin the preceding main receipt and remain historical
provenance; their counts are included in the canonical total, never added again.
The registered policy is now integrated, with current admission governed by the main receipt. Historical narrative follows.

**Status:** universal separately kernel-checked constructors, ordinary codecs,
count laws, actual fields and scoped dilation minima; independent typed/native
replay is complete. Four reusable modules have 47 audited declarations:
BooleanBranches (3), MarkerFrame (18), ArithmeticScale (9) and BalancedMarkers
(17). Their JSON receipts contain current source hashes and standard-axiom
logs. These are research proofs, separate from the canonical 3,508-declaration
receipt and production. Mathematical/formalization novelty is unestablished.

For positive indexed weights a with S=sum(a)=2T, emit
[1,1]+[2*x for x in a]. The half-total is 2T+1. With the first bit false,
the second bit must be true: a tail of even weights cannot reach an odd
half-total. The remaining equation is 2*sum(selected a)=2T. Thus the proposed
ordinary codec is (false,true)+source bits, with tail projection decoding.
For n>0 its parameters are N=n+2, common field w(2M), payload N*w(2M),
M=max(a),w(x)=max(1,bit_length(x)). The empty true shortcut comes first.

The same argument works for any integer dilation d>=2: a marker-free tail
sum is divisible by d while its target d*T+1 is not. Dilation two is
pointwise minimum among those positive integer dilations. Actual retained
weights, bit fields, normal/raw count maps and template limits now have
Lean proofs and implementation checks. A GCD-normalized source can be scaled
by two instead; a target not divisible by the weight GCD is already false.
Compare every valid branch rather than claiming this candidate always wins.

Unscaled unit markers [1,1]+a have the exact normalized count law
C(T)+C(T+1), where C(u) counts indexed source subsets of sum u. Selecting
the second marker contributes C(T); leaving it false contributes C(T+1).
They are parsimonious precisely when the extra count is zero. A proved
arithmetic gap/residue certificate can justify that branch. Aggregate count
ratios alone do not supply a uniform-fiber decoder.

## Independently enumerated controls, 2026-11-14

| Source and target | Source count | Retained two-anchor payload | Candidate | Candidate payload | Normalized count | Raw count |
|---|---:|---:|---|---:|---:|---:|
| Six unit weights,T=3 |20|24|[1,1]+six twos|16|20|40|
| Six unit weights,T=3 |20|24|eight unit weights|8|35|70|
| (2,5,7),T=7 |2|20|(1,1,2,5,7)|15|2|4|
| (2,5,7),T=7 |2|20|(1,1,4,10,14)|20|2|4|

All 256 and 32 target worlds respectively were checked, with exact native
model sets. The valid candidates' full model sets equal the proposed prefix
codec images; the unscaled six-unit control fails that equality. The existing
AnchorPartition.zero_shift_decision_counterexample also provides a false
source with a spurious unscaled-marker target: (2),T=1 emits (1,1,2).

The arbitrary-marker frame proves both inverse maps whenever the unwanted
tail sum is excluded. Without that exclusion, it proves exactly the extra
count shown above. ArithmeticScale supplies divisibility certificates;
BalancedMarkers proves d=2 minimizes common fields and dense payload among
d>=2, with payload <=(n+2)*(b_a+1). This is a minimum in that stated dilation
class, not a minimum over all positive partition encodings. The reference can
still win, so both useful scenarios must be retained.

## Complete typed replay

`python np/tmp/balanced_native.py` executes the actual Lean constructors and
both inverse maps. Its 603 source profiles contain 585 valid balanced inputs
and 18 invalid/restriction controls. The replay checks 1,192 codec profiles:
585 each at d=2 and d=3, plus 22 gap-certified profiles. It compares all 56,834
source worlds and 227,336 target worlds, 8,614 ordinary inverse pairs in each
direction and 17,228 raw-phase inverse pairs in each direction. The source
library includes complete positive weights 1..3 through six items, padded
headers and 128-bit boundaries.

Another 585 ungated controls check 28,300 source and 113,200 target worlds.
They contain 563 extra-model cases and 36 decision failures. These are explicit
invalid-reduction controls, not exact variants. There are 108 positive cases
where d=2 beats the retained reference payload and 18 where the reference wins.
All 27 field/inverse/count/type/route corruptions are rejected. The recorded
process-tree peak is 1,289,179,136 bytes under a 1,500,000,000-byte cap.
See balanced_native_verification.json, balanced_cases.json and the retained
typed examples. Bounded enumeration supplies fixture gap certificates; it is
not an unrestricted polynomial-time gap recognizer.

Reproduce the finite controls without either solver:

```python
from itertools import product

def worlds(n):
    return product((False, True), repeat=n)

for a, target in [((1,)*6, 3), ((2, 5, 7), 7)]:
    source = {w for w in worlds(len(a))
              if sum(x for x, b in zip(a, w) if b) == target}
    for scale in (1, 2):
        values = (1, 1) + tuple(scale*x for x in a)
        raw = {w for w in worlds(len(values))
               if 2*sum(x for x, b in zip(values, w) if b) == sum(values)}
        normalized = {w for w in raw if not w[0]}
        expected = {(False, True) + w for w in source}
        payload = len(values)*max(values).bit_length()
        print(a, scale, payload, len(normalized), len(raw), normalized == expected)
```
