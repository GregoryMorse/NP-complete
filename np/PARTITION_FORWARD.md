# Subset Sum to positive Partition: canonical proof scope

The shared forward portfolio and its counting/size proofs are in
`formal/NPFormal/Numeric`. Admission is established by the current canonical
[verification receipt](formal/verification.json), including its explicit axiom
audit and independent complete-world replay. The registered Python constructor
now uses the shared plan in `encodings/partition_forward.py`. The historical
ternary/two-anchor construction is frozen as the unregistered
`sum_to_partition_reference`; research comparisons call it explicitly.

Let the source have indexed nonnegative weights `a`, item count `n`, target `T`,
total `S`, maximum `M`, `z` zero entries and declared positive fields `bA,bT`.
Write `bits(v)=max(1,v.bit_length())`. Duplicate and zero weights retain separate
Boolean witness coordinates.

The positive Subset Sum adapter sets

```
R = max(T, max(0,S-T))
C = R+1
H = C*(2^z-1)
N = n+z
T' = T+H
S' = S+2H
```

Keep each positive item in source order. Replace the j-th zero, starting at zero,
by two copies of `C*2^j`, with choices `(w_j,not w_j)`. The maximum emitted weight
is `max(M, C*2^(z-1))` when `z>0`, otherwise `M`. The exact minimum common item
and target fields are the bit lengths of those actual values. `ZeroSound`
proves that no extra target models exist. `ZeroDominance` proves minimality of
`C` and monotone field/payload dominance within this superincreasing pair class.
This is not an optimum over all zero-bit encodings.

The total forward policy uses these branches:

| Source condition | Emitted positive Partition weights | Count/codec |
| --- | --- | --- |
| `T>S` | `(1)` | Both model sets empty; minimum positive false format |
| `n=0,T=0` | `()` | Unique empty witness; raw factor one |
| `a=(0,0,0),T=0` | `(1,1,2,2,2,3,3)` | Eight ordinary models, raw sixteen; direct codec |
| `2T'<S'` | `(S'-2T') + expanded_weights` | First bit false, complement expanded choices |
| `S'<2T'` | `(2T'-S') + expanded_weights` | First bit false, retain expanded choices |
| `S'=2T'` | Choose smaller actual dense payload of `(S'+1-T',T'+1)+expanded_weights` and `(1,1)+2*expanded_weights`; tie goes to the first | Reference complements expanded choices; parity retains them |

The special three-free-bit branch precedes positive expansion. Each nonconstant output uses minimum fields for its actual emitted values;
`PartitionPolicy.witnesses` proves both ordinary inverse laws. The normalized
Partition witness requires its first bit false. The raw Partition convention
has twice as many models whenever the output is nonempty and the same count
when empty. `PartitionOrientation` gives the actual orientation-tag bijection;
division recovers the source count. Positive cases explicitly test the strict
factor-two inequality, while false cases test zero on both sides.

The complete destination vector is determined by these emitted lists: item
count is `n+z+1` for a single anchor and `n+z+2` for a balanced candidate; the
common field is `bits(max_weight)` and dense payload is their product.
`PartitionVectors.parameters` and `payload` prove the complete piecewise source-vector formulas, including the chosen balanced field minimum. `PartitionPolicy` inherits a payload bound `(2n+2)*(4n+bA+bT+2)` and dominance against
the two-anchor reference after the same positive expansion. `SingleAnchor`
proves uniqueness of the single anchor under the retained-tail identity or
complement codec and strict payload improvement for unbalanced instances.
`BalancedMarkers` proves the dilation-two minimum in its marker/dilation class.
These claims do not establish an unrestricted transformation optimum.

`CountedSpan` is a reusable, broader two-sided contract with an explicit
`A x Fin(left) <-> B x Fin(right)` witness bijection and
`#A*left=#B*right`. Both tags are positive and recovery uses exact integer
division. Counts alone never manufacture an efficient witness bijection.
Ordinary exact and uniform-expansion reductions embed into this contract.

`FreeThreeFrontier` separately closes the positive integer Subset Sum format
frontier for a source of three free bits, in coordinates
`(N,itemBits,targetBits,densePayload)`:

| Attaining target | Vector | Models |
| --- | --- | --- |
| `(1,1,1,1,2)`, target 3 | `(5,2,2,12)` | 8, exact ordinary codec |
| Eight unit weights, target 1 | `(8,1,1,9)` | 8, exact ordinary codec |

Every positive-integer target with `8*q` models for any positive integer `q`
is weakly dominated by one of these two targets in those coordinates. The
proof has no item/helper/coefficient bound. Positive-target antichains, a
four-bit chain decomposition, all-arity binomial counting and low-target model
bounds supply the exclusions. This does not cover raw numeric target costs,
runtime, tag storage, general rational contraction, nonnegative targets or a
compulsory strict-only frontier. Decision-only encodings can resolve this
particular true source to the empty instance, so the counting frontier must
not be called a decision frontier. The five-item block's derived normalized
Partition target has seven items, field three and raw count sixteen.

The canonical replay includes 823 accepted source cases, 14 malformed-format
controls and one valid-format case excluded by the six-source-bit replay cap.
It executes 4,081 valid construction profiles, 57,772 source and 529,194 target
worlds, and 10,620 ordinary inverse pairs in each direction. The actual registered
emitter is compared against the typed policy on every accepted source case,
including both maps; the typed closed vector is also checked at runtime.
Three retained fixed reference profiles add 24 source and 416 target worlds.
All 46 corruption controls must fail, including substituted branches and valid
target images attached to the wrong source. There are 627 strict legacy-payload
savings; the direct block improves two profiles against the binary base portfolio.

The direct seven-item target has vector (N,b_a,payload)=(7,2,14), improving the
old composed (7,3,21) point. Its normalized masks are
`[30,44,52,56,76,84,88,98]`. The direct and inverse word maps are proved on all
128 target codes and all eight source codes, then lifted to ordinary witnesses.
The count proof is symbolic: any weight function equal to the specified vector
has eight normalized and sixteen raw models. Keeping that weight argument
symbolic prevents eager closed-count normalization during Lean elaboration;
this does not weaken the statement. The vector's fields are minimum for its
emitted values. A separate 3,431-profile/297,726-world bounded search uses both
DP and independent full-world counts; it establishes no unrestricted gadget
minimum. [Research record](RESEARCH_RESULTS.md#rr027-direct-positive-partition-block-and-composition-context).

Historical staged proofs and replays remain in `research/partition_tags`.
`formal/numeric_promotion.json` records import-only translations of 392 reviewed
functional declarations; four inductive type/constructor declarations are also
explicitly included in the canonical axiom audit. They are not extra grid cells
or independent novelty claims. General zero-block compilation, remaining numeric adapters, machine runtime and full k=50 closure
remain open.
