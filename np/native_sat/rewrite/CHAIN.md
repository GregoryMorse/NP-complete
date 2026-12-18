# Certified sorting of signed SAT blocks

The [opt-in rewrite tool](README.md) can order all interchangeable blocks
of one detected group. The implementation is in [lex.hpp](lex.hpp). See
the [retired-input experiment](../../benchmarks/atlas07/README.md) for
solver, proof and checker costs.

```sh
python -m np.native_sat.rewrite.build
python -m np.native_sat.rewrite.run input.cnf --mode chain --cap-ms 5000 --backend cadical --proof answer.lrat
python -m unittest np.tests.test_native_chain
```

The overall solver limit defaults to 60 seconds. The fixed-mode rewrite cap defaults
to 250 ms, which is too short for the 50-block example. We used 5,000 ms
for the comparative runs. An expired cap discards the whole rewrite.

| Mode | Backend constraints |
| --- | --- |
| `auto` | Try the 0.5 frontend, then adaptive selection, then CDCL |
| `adaptive` | Compare selected key bits, exchange whole blocks, keep partial bounds |
| `sym` | Original 0.6 detector and one signed bit comparison |
| `lex` | First pair of the new group, all r key bits |
| `chain` | All k blocks in ascending lexicographic order |
| `relabel` | Identical exchanges, final variable names, header and remapped input as `chain`, with all ordering clauses removed |

## Detection and scope

A block is an ordered list of r signed literals. Its key is the list of
truth values of those literals, false first. Blocks have disjoint underlying
variables. Exchanging two blocks exchanges the values at corresponding
signed positions and also exchanges their complements.

Four rounds of signed incidence refinement propose buckets of similar
clauses. The detector tries pairings by exclusions and by incidence colors.
It also expands around a uniquely colored literal using its binary
neighbors. Shared occurrences with the same relative polarity can identify
corresponding positions in two expanded blocks. These heuristics have no
authority to add clauses. The implementation checks every transposition
in the chosen group by comparing each affected clause image against the
sorted input clauses. Setwise fixed clauses count as touched.

Search retains at most 64 candidate rows per bucket, tries blocks up to
128 positions and bounds candidate checks, literal work, total touched
clauses (700,000 with repetition) and prefix additions (2.5 million).
The earlier [input restrictions](README.md#proof-handoff-and-limits)
also apply. The 0.6 single-comparison support limits apply to `sym`.
A miss does not establish that the input lacks symmetry.

## How to certify a comparison

[Heule, Hunt and Wetzler](https://www.cs.cmu.edu/~mheule/publications/sbp.pdf)
describe symmetry chains and sorting networks for DRAT. This implementation
uses a quadratic min-extraction network and local LRAT witnesses.
We make no claim of priority or optimal comparator count.

For equal-width keys X and Y, construct suffix bits backwards. At the
last position set g to x AND NOT y. At every other position set g to
the majority of x, NOT y and the next g. A majority gate takes six RAT
clauses, three in each polarity. The selector q is the first g and means
X is strictly greater than Y. The existing conditional-swap construction
makes L the smaller key and H the larger one. Every affected input clause
is transported in two RUP additions from its current representative and
the current representative of its permuted original. Fresh representatives
let us update each input ID without rewriting the index.

To witness X ≤ Y, let the first suffix be active. One Boolean p per
later suffix suffices. For each active position the three clauses are

```text
¬pᵢ ∨ ¬xᵢ ∨ yᵢ
¬pᵢ ∨ ¬xᵢ ∨ pᵢ₊₁
¬pᵢ ∨  yᵢ ∨ pᵢ₊₁
```

Omit the first guard and the last two continuations at the end of the
key. Equality forces continuation. A strictly smaller bit permits stopping.
Thus the existence of the auxiliary bits is equivalent to lexicographic
order. Later auxiliary bits can have several satisfying assignments.

**Conditional transport.** Under q false the negated g bits witness
X ≤ Y. Under q true the positive g bits witness Y ≤ X. Mux the two sets
of witnesses, then prove each resulting clause C in two steps. The
first derives C ∨ q from the selected wire implications and the normal
premise. The second uses that split to force q and the swapped premise
to derive C. The same template transports a previous lower bound and
proves L ≤ X, using all active suffixes for the equality branch.

**Transitivity.** Suppose a and b witness X ≤ Y and Y ≤ Z. At each later
position define the new activation as a AND b. Number the three local
clauses above 0, 1, 2. Under a falsified output clause first propagate
both activations from their conjunction, except at position zero where
they are implicit. Use these hints, with A denoting the first comparison
and B the second.

| Output | Ordered local hints |
| --- | --- |
| 0 | A0, B0 |
| 1 | A1, A0, B1, next conjunction |
| 2 | B2, B0, A2, next conjunction |

The second row forces the middle bit true and both continuations. The
third forces it false and both continuations. This supplies explicit
unit-propagation witnesses for transitivity.

## Maintaining the chain

At the start of pass i, the preceding output is a lower bound for every
remaining input. Exchange the running minimum with each later row in turn.
For each exchange derive L ≤ H. After the first exchange also derive
L ≤ the preceding minimum. Carry the preceding output's lower bound
through the selector. At the end keep its comparison with the final
minimum. Walk the stored decrease edges **backwards** to derive a lower
bound from the new minimum to every remaining H. Each temporary minimum
needs at most one path to the final one. Earlier comparisons do not have
to be symmetries of the next exchange.

Delete everything except the remapped formula and the k−1 adjacent
orders. The [Lean development](../../formal/NPFormal/LexSelection.lean)
proves selector semantics, the order encoding, the transitive witness
step, permutation and sortedness of the network, adjacency equivalence
and uniqueness of the sorted representative. The satisfiability theorem
assumes invariance under the block permutations. The C++ detector,
emitter and LRAT checker lie outside the Lean proof.

Sorting leaves one **projected key tuple** per orbit. If equal keys have
multiplicities d₁, …, dₕ, its orbit size is k! divided by the product of
the dᵢ factorials. Only pairwise distinct keys give k! different arrangements.
Raw SAT counts also include auxiliary bits and unused variable numbers.
Neither orbit sizes nor a single comparison bound CDCL runtime.

## Exact implementation counts

Let N = k(k−1)/2, D = (k−1)(k−2)/2, E = (k−2)², and T be the sum of
affected original clause counts over the N exchanges. Use k ≥ 2 and
r ≥ 2. The first suffix guard is implicit throughout.

| Component | Occurrences | Additions each |
| --- | ---: | ---: |
| Suffix selector and 2r output wires | N | 14r−3 |
| L ≤ H | N | 10r−8 |
| L ≤ preceding minimum | D | 9r−7 |
| Transport prior lower bound | D | 10r−8 |
| Backwards transitive composition | E | 6r−5 |
| Original clause image | T | 2 |

The prefix uses **N(24r−11) + D(19r−15) + E(6r−5) + 2T** additions.
The fresh variable count is **3rN + (r−1)(N+2D+E)**. The final CNF
has **m + (k−1)(3r−2)** clauses. The deletion list length is the number
of additions minus the number of final ordering clauses. In the relabel
control the final CNF has m clauses. Each pass with d comparisons needs
d−1 output compositions and max(0,d−2) path compositions, giving E in
total. Lean checks the triangular and square sums. The compiler checks
the aggregate emitted counts and the tests independently count the
touched clauses, including repetitions across exchanges.

## Adaptive partial selection

For the [0.9 controller](../../benchmarks/atlas09/README.md), automatic
block discovery runs after the structural frontend on inputs up to
120,000 clauses and 8 MB. These are heuristic screening limits. Use
`--mode adaptive` to try the block compiler directly on larger inputs.
An applied rewrite always uses CaDiCaL. The fallback can be CaDiCaL,
Kissat or AE-Kissat-MAB.

The [0.8 experiment](../../benchmarks/atlas08/README.md) separates block
size r, key width w and pass count p. Every exchange still transports all
r variables and every touched original clause. Only the selector and
order witnesses see the first w ranked bits. For 1 ≤ p < k keep adjacent
links from block 1 through block p and the k−p bounds from block p to
every remaining block. For p = 1 this is a star. For p = k−1 this gives
the full chain. No order within the remaining tail is required.

The [Lean proof](../../formal/NPFormal/PartialSelection.lean) equates
these retained bounds to taking p successive suffix minima. It lifts
the permutation of potentially equal keys to a permutation of the whole
payload, proves equisatisfiability assuming block invariance, and counts
exchanges. A short key or partial sort may leave multiple representatives
of an orbit. This rewrite has no constant model-count divisor.

### Proposing a group

The [adaptive search](adaptive.hpp) tries up to 256 blocks in the original
search and also tries up to 32 high-incidence same-colour seeds inside clauses of length 3–64.
The 0.8 search required monochromatic clauses. The 0.9 search keeps
any subset of at least three literals sharing the same signed colour. For a candidate transposition it propagates
pairs through incident clauses with unique matching signatures. A tag
combines literal colour with a candidate owner tag at the active seed
width. Conflicting owners are ranked by shorter clause, then higher
degree and earlier input ID. Ambiguous alignments can miss symmetries.
Disjoint slices sharing the same first block form a candidate. The first
pass checks the star generators by original clause images, which suffices
to generate the symmetric group. Every other exchange used in the proof
is also checked. Hashes, traversal order and ranking scores alone never
authorize moving a clause.

Rank a coordinate by the sum over its two polarities of distinct *other*
block variables forced in one binary step. Break ties by lower multiplicity
of its orientation-independent colour, then larger cross-block incidence
(weight four for a binary, one otherwise). A top coordinate with multiplicity
one and score at least two gets w = 1 if it beats the runner-up on score
or the runner-up colour repeats. Otherwise use w = r. This is a heuristic.
On the retired relativized pigeonhole input the winning score and runner-up
are **both five**. The colour tie-break makes the difference.

### Exact counts for this compiler

Let T sum original clause incidences per exchange, counting a clause once
per exchange even if both blocks occur. Define

- N = pk − p(p+1)/2 exchanges,
- A = N − p decreases and B = N − (k−1) prior lower bounds,
- E = 2N − 3p + [p = k−1] backward transitive compositions.

| Quantity | Exact value |
|---|---|
| Prefix additions | N(8r+16w−11) + A(9w−7) + B(10w−8) + E(6w−5) + 2T |
| Fresh variables | N(2r+w) + (w−1)(N+A+B+E) |
| Backend clauses | m + (k−1)(3w−2) |

For a pass with j exchanges the two backwards walks use j−1 and
max(0,j−2) compositions. Their sum over the passes yields E. The
implementation checks its emitted counts. With w = r and p = k−1
these reduce to the full-chain formulas above.

Adaptive plans use k ≥ 3 and cap T at 120,000 and additions at 450,000.
Estimate the next complete pass using the first swap's touched count.
Full symmetry makes the counts uniform on a duplicate-free input.
Repeated clause copies may have different multiplicities, so the exact
limits are checked again. A failed plan is discarded. The controller
allows 90 ms for discovery and a separate 1,500 ms for emission after
the plan is checked. These are elapsed-time guards subject to process
startup and scheduling jitter. The original global deadline still applies.
Use `--passes` to bound p or `--width` to select w up to r. Both default
to zero for automatic choice.
