# Three free bits in positive Subset Sum

Canonical promotion update: the mathematical modules described here are now in
`formal/NPFormal/Numeric`, with explicit axiom audits and complete typed replays
in the standard verifier. [Current scope](../../PARTITION_FORWARD.md) and the
[main receipt](../../formal/verification.json) determine admission. Earlier
staging manifests pin the preceding main receipt and remain historical
provenance; their counts are included in the canonical total, never added again.
The registered policy is now integrated, with current admission governed by the main receipt. Historical narrative follows.

Research staging, 2026-11-14. Exact constant-block codecs, fields and counts are
kernel checked in FreeThree.lean (23 declarations). The actual Lean codecs
also pass independent typed/native replay. Production and canonical admission
remain separate. No literature-first construction or formalization is claimed.
The later follow-up in verification_extra.json adds 56 checked declarations:
PositiveSubsetOrder (6), SpernerFour (10), FreeCodes (2), FreeThreeOneHot (13),
LowTargetCounts (7), SmallOnes (11) and FreeThreeFrontier (7). It supersedes
the intermediate status at RR026's snapshot: the full pure/positive-uniform
encoded-field frontier below is now separately kernel checked. Together with
the shared closure there are 392 distinct audited research declarations, with
no extra canonical coverage.

The source is three indexed zero items, target zero: all eight Boolean words
are solutions. Positive weights (1,1,1,1,2), target 3, have exactly eight models.
Use two source bits to choose index j in 0..3. The third bit selects the form:
select weight 2 and only unit j, or omit weight 2 and select the other three
units. The inverse reads that bit and the unique selected/missing unit.
The kernel verifies all eight code images, both inverses on all 32 target
codes, their Boolean-vector lift, and the ordinary Subset Sum witness map.

| Pure construction | N | Common item bits | Target bits | Dense payload |
|---|---:|---:|---:|---:|
| Five-item block | 5 | 2 | 2 | 12 |
| Eight unit items, target 1 | 8 | 1 | 1 | 9 |
| Paired binary-tag reference | 6 | 3 | 3 | 21 |

The one-hot form encodes the three-bit integer as the unique selected item.
Its complete 256-world Python/native check is in verify_zero_blocks.json.
FreeThreeOneHot now proves its ordinary codec, count and fields, using the
shared FreeCodes lift; the actual typed replay checks all 256 target and eight
source worlds, both inverses and five corruption guards. These are two useful size tradeoffs, so a
minimum item count is not the same as minimum dense payload.

Composing the five-item block with proved balanced parity markers gives
positive first-false partition weights (1,1,2,2,2,2,4), N=7, item bits=3,
payload=21. It has eight normalized and sixteen raw oriented models. The
paired reference instead has N=8, item bits=4 and payload=32 for this source.
Both typed ordinary inverses, normalized counts and raw count law are proved.
The replay checks all 32 Subset Sum and 128 partition target worlds, 16 source
worlds, 16 inverse pairs in each direction and 16 raw-phase pairs each. Ten
malformed field/count/inverse/world records fail. A separate ten-model control
is explicitly nonparsimonious.

## Checked isolated positive-format frontier

This argument covers arbitrary positive integer weights, target and witness
codecs. PositiveSubsetOrder/SpernerFour prove N>=5. LowTargetCounts proves
the generic zero/one-target count bounds, SmallOnes proves the all-arity
binomial count law and checked small-binomial residue obstruction, and
FreeThreeFrontier.frontier_cover proves the complete two-point cover for
8*q models, arbitrary integer q>0. Both ordinary pure constructions attain
the points and their vectors are incomparable. The proof uses only the
standard admitted axioms; no helper, coefficient, target or decoder search
bound remains in this encoded-field frontier.

Every target-sum family with strictly positive weights is an antichain under
proper inclusion: adding an item strictly increases the sum. The sixteen
four-bit subsets have the following six disjoint increasing chains, written
as little-endian integer masks:

```
0 < 1 < 3 < 7 < 15
2 < 6 < 14
4 < 5 < 13
8 < 9 < 11
10
12
```

At most one subset in each chain can have a fixed weighted sum. Hence a
four-item positive instance has at most six solutions. Fewer items can be
padded to four with weights T+1, which are forced unselected and preserve the
count. Any target with 8*q models, q a positive integer, therefore needs N>=5.

For 5<=N<=7, an item field of one bit forces every positive weight to be one.
Its possible positive model counts are respectively {1,5,10}, {1,6,15,20}
and {1,7,21,35}. None is divisible by eight. Thus any admitted positive-uniform
target in that range has item field at least two. Target zero has one model;
target one has at most N models, so its target field is also at least two.
The five-item block attains the resulting lower coordinates (5,2,2).

For N>=8, positive declared fields are at least one, and the one-hot instance
attains (8,1,1). Consequently the complete (N,item bits,target bits,payload)
frontier for pure parsimony, and for positive uniform factors allowing q=1,
is exactly (5,2,2,12) and (8,1,1,9). Every strict q>1 instance is dominated by
one of these pure constructions; no strict variant is retained for this
isolated source under the user's dominance policy. This does not classify the
strict-only frontier when strict multiplication is compulsory.

General two-sided count recovery is a wider contract: an empty true target
with an explicit eight-element source tag recovers this source count by
multiplication. The two-point frontier above concerns exact counts and positive
integer target expansion, not arbitrary rational count contraction. The
CountedSpan library distinguishes these contracts explicitly.

The decision-only source is always true and admits the minimum-format empty
true target (N,item bits,target bits,payload)=(0,1,1,1). It does not preserve
the eight source models. The chain argument is an elementary small Sperner
bound; mathematical priority and prior use of this exact arithmetic block
have not been reviewed.

The cost vector is specifically (N,item bits,target bits,dense payload).
Raw numeric target values, algorithm running time and count-tag storage are
not optimized by this theorem. The decision-only constant shortcut above is
a separate semantic observation, not an admitted whole-instance NP shortcut.

## General block compiler: proposed, not admitted

A triple block of tag size c contributes target shift 3c, total 6c and defect
in [-3,3]. With residual radius R, successive minimal dominance tags for such
blocks multiply by four; single paired bits multiply by two. For z=3b+r,
0<=r<3, the proposed expansion has

```
C = R+1
H = C*(4^b*2^r-1)
N_positive = n+2b+r
target_positive = T+H
total_positive = S+2H.
```

This would save b items and b tag-growth bits compared with pairing every
zero independently. It needs a generic varying-defect separation proof,
layout/codecs for regrouped source indices, actual fields, exhaustive mixed
zero-position tests and a literature review. Neither this general compiler
nor its optimality is admitted by the fixed-block result.
