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

The overall solver limit defaults to 60 seconds. The rewrite cap defaults
to 250 ms, which is too short for the 50-block example. We used 5,000 ms
for the comparative runs. An expired cap discards the whole rewrite.

| Mode | Backend constraints |
| --- | --- |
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
