# Binary tags for indexed zero items

Shared numeric proofs, production policy and retained historical experiments.
The complete shared and follow-up wave is promoted as 32 canonical modules,
392 reviewed functional declarations and four explicit inductive type/constructor
audit entries. [Canonical scope and formulas](../../PARTITION_FORWARD.md) and
[the main receipt](../../formal/verification.json) determine current admission.
The earlier research manifests/replays below are retained historical provenance;
they pin the previous main receipt and are not extra current proof coverage.
The registered constructor now uses the proved policy and direct 14-bit fixed block; the ternary constructor is a named unregistered reference. The full ordinary positive expansion,
tighter residual base, actual fields and polynomial bounds are described in
[ZERO_ITEMS.md](ZERO_ITEMS.md). [FREE_THREE.md](FREE_THREE.md) records both fixed
attaining blocks and the now kernel-checked complete encoded-field frontier.
The older S+1 experiment below remains a retained special case.
The reverse partition-to-Subset Sum map and shared field/false normalizer are
now [canonical proof sources](../../SUM_NORMALIZATION.md). Staged reverse-map
receipts are historical and add no coverage; their Lean files are compatibility
imports.

The [written payload proof and replayable finite certificate](PAYLOAD_PROOF.md)
record separate isolated-source format bounds. Normalized exact needs 14 bits,
raw exact needs 10, raw strict division needs 14, and normalized strict
division needs 16. The same bounds and attaining witness maps are in the
canonical Lean source, with admission tracked by the main verification receipt.

## Historical two-anchor comparison

The frozen positive, first-false partition reference uses paired tags
`(S+1)*3^j` for zero items. Binary tags
`(S+1)*2^j` preserve the same two anchors, witness layout and ordinary maps.
This is an improvement over the project's reference, with mathematical and
formalization novelty unestablished. Binary superincreasing weights are standard.

For z zeros, let H=(S+1)*(2^z-1). When 0<=T<=S the output contains n+z+2
positive items: anchors S-T+H+1 and T+H+1, each original positive item, and
two copies of each binary tag. The first output bit is false. Half the output
sum is V+1, where V=S+2H is the sum after the two anchors. Since all remaining
items together sum to V, the second anchor must be selected. Complementing
the remaining choices then gives the equality

```
sum(original selected positive items) + sum(c_j*tag_j) = T+H
```

with c_j in {0,1,2}. If the largest j with c_j!=1 existed, its tag would exceed
S plus every smaller tag, so the smaller tags and source residual in [-S,S]
could not cancel it. Thus every c_j=1 and the original selected sum is T.
Each paired choice recovers exactly one indexed zero-item bit. Both ordinary
inverse laws are those of this retained comparison layout. T>S retains the
one-item impossible output. Empty instances and repeated positive items remain
indexed; original zero items remain independent choices.

The full destination vector in the feasible-bound branch is N=n+z+2,
b_a=max(1,bit_length(max(max(original items, default=0),
H+1+max(T,S-T)))), payload=N*b_a and witness bits=N. All output weights
are at most (S+1)*2^z, so b_a<=bit_length(S+1)+z. With positive declared
source width b, the weaker b_a<=b+bit_length(n+1)+z gives a polynomial
encoded-size bound. The impossible-bound branch has N=1, b_a=1, payload=1.
These exact parameter identities were first checked numerically. The complete
typed destination adapters, ordinary maps and polynomial payload bounds are
now separately proved by ZeroSum/ZeroBounds and the forward portfolio. This
does not itself describe the newer production selector or prove unrestricted
optimality.

Within the explicit class where each integer tag exceeds S plus all earlier
tags, binary tags are pointwise minimal: the first is at least S+1, and each
successive minimum doubles. This proves a meaningful template-class minimum,
not optimality over all partition encodings, item counts or arbitrary codecs.
The candidate Lean core in `Superincreasing.lean` states binary attainment,
pointwise minimality, the exact geometric sum and dominant-digit isolation.
It also proves arbitrary-length signed noncancellation and the Boolean-pair
characterization. All **13 declarations are kernel checked** with only the
standard allowed axioms, and 45 actual Lean tag sequences agree with independent
integer arithmetic. The replay uses a 1 GB process-tree cap and measured peak
commit 859,873,280 bytes. Source/runner/toolchain hashes and the full axiom log
are in `Superincreasing.json`. Full constructor and codec refinement now lives
in the additional research modules and current closure linked above; none of
this separate receipt adds coverage beyond the promoted canonical audit.

The independent experiment uses actual native model sets and all small target
worlds. Its source-current receipt records exact counts and both inverse maps,
pointwise nonincrease of emitted numbers, and strict bit improvements. A raw
oriented-partition control has twice the count on positive small cases, zero
on negative cases and exact division by two. These controls reuse the same
weights and are not extra registered variants.

Example: four zero items with T=0 previously emit
`[41,41,1,1,3,3,9,9,27,27]` (six bits per item). Binary tags emit
`[16,16,1,1,2,2,4,4,8,8]` (five bits per item). Both normalized problems have
16 witnesses; the raw oriented control has 32. This saves ten dense payload
bits without changing item count or witness layout.

Replay: `python np/research/partition_tags/experiment.py` (200 MB cap). Larger
cases compare complete native model sets, with complete invalid-world testing
explicitly restricted to target dimensions <=12.
Replay the proof with `python np/research/partition_tags/verify_core.py` (1 GB cap).

Primary background: [James Aspnes's course notes](https://cs.yale.edu/homes/aspnes/pinewiki/SubsetSumReduction.html)
describe the classical subset-sum/partition direction but leave the details
as an exercise; they do not certify this counting convention. The
[York University cryptography handout](https://garsia.math.yorku.ca/~zabrocki/math4161w11/protect/cleanslides/knapsack_slides.pdf),
PDF page 1 (zero-indexed), defines superincreasing sequences and illustrates
decoding with powers of two. These establish background, not novelty of the
present zero-item adapter or the exact cost comparison. P05 in the main
paper ledger already records Bartlett's 2025 compendium; its specific
partition counting proof still needs comparison with this implementation.
