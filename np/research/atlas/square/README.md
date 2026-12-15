# Optimal private contacts for Max Cut

[Open the two-literal example](https://gregorymorse.github.io/NP-complete/atlas/#route=AT-min-K25-cut-3sat&example=binary&gadget=square) · [Filter the 49 routes](https://gregorymorse.github.io/NP-complete/atlas/#map=square) · [Checked declarations and replay](../../../results/atlas-square-lean.json)

The converter needs a clone of one bit, possibly inverted. One scoring edge
touches the clone, so a wrong value can gain one point. How small can a
private graph be if the correct clone must always win?

## What is fixed

In the general branch, keep the existing OR tape and normalized signed cut
polynomial, including the anchor. Every unit of absolute coefficient uses
one scoring edge. At most one unit per positive pair can use a direct edge.
All other units use one clone each. Its guard can be **any simple undirected
graph** on the reference bit, clone and private helpers. There is no
restriction on edges among the helpers. Distinct guards have disjoint
private vertices and separate costs. The soft contact is outside the guard.

A correct clone must win strictly even when the scoring edge prefers the
wrong value. The lower bound allows ties between helper words for the
correct clone. This includes constructions with a unique best extension.
It excludes enforcement shared between contacts, auxiliary vertices that
also score other terms, and changing the signed polynomial.

## Why four edges

Write `b` for the reference and `c` for the required clone. For each
fixed reference, some assignment of the helpers must beat every assignment
with the wrong clone by at least two guard edges. Flipping only the clone
shows that its cut degree is at least two. The same holds for the reference,
since flipping the reference and then complementing every bit preserves
the score and flips just the clone among the terminals.

* **Copy.** The edge between equal terminals cannot contribute. Each
  terminal needs two cut edges to helpers. Simplicity requires two
  different helpers and the two terminals together need four edges.
* **Invert.** If the terminals are adjacent they share one cut edge.
  Each must still have a helper neighbor. At least one edge must join two
  helpers. Otherwise the wrong clone can agree with the reference and put
  all helpers on the other side, cutting every incidence and losing at most
  the terminal edge. This forces at least two helpers and four edges in
  total, including when there is no terminal edge.

[ContactGuards.minimum and tight_shape](ContactGuards.lean) prove the
bounds and the incidence counts at four edges. Both signs attain them.
Put the clone across the square from the reference for a copy, or next
to it for inversion. Cutting all four edges fixes both helpers uniquely.

| Required polarity | Best guard score | Best soft score when the contact prefers the wrong value | Total |
|---|---:|---:|---:|
| Respected | 4 | 0 | 4 |
| Flipped | 2 | 1 | 3 |

The live illustration scores all four helper words for each clone value.
If the displayed contact already prefers the correct value the totals
are 5 and 2. Without a displayed witness the inset uses the adverse case.

## Exact graph and count

Let B be the number of signed vertices, including vertex zero. Let T be
the signed threshold, U the sum of absolute coefficients, N the sum of
absolute negative coefficients, D the number of positive pairs and
C = U − D. The [computed output](SquarePlan.lean) has

* **B + 3C vertices** and **D + 5C edges**,
* threshold **T + N + 4C**.

The negative units contribute N because replacing a negative cut score
with a positive score on the inverted endpoint adds one. A competitor
with fewer direct edges pays for more guards. [SquareMinimum](SquareMinimum.lean)
proves feasibility and both lower bounds together, even in a relaxation
that permits either sign per guard.

[SquareBlock](SquareBlock.lean) scores the actual five edges and proves
equality exactly for the computed extension. [SquarePlan](SquarePlan.lean)
iterates this on finite vertex indices, proves edge uniqueness on distinct
signed pairs, and retains the anchor through projection and edge sorting.
The signed score is bounded above by T on anchored words in this compiler.
This saturation hypothesis matters. With slack at the threshold, a
suboptimal helper word might also be accepted.

[SquareCut](SquareCut.lean) composes the inverse maps through the OR tape,
polynomial and signed cut. It handles SAT and width-at-most-three SAT.
One witness is a cut with vertex zero on side zero. Counting both
orientations would change the contract.

An empty clause or contradictory unit formula emits the empty graph at
threshold one. For a consistent all-unit formula with n declared bits,
P distinct positive units and M distinct negative units, the output has
n + 1 + M vertices and P + 2M edges, all required. The unit comparison
keeps one private pin per constrained bit. A positive pin needs an edge.
A negative pin needs a helper and two edges to enforce equality with the
anchor. Unmentioned bits remain free.

## Reproduction

From the repository root with the pinned, audited Lean library available, run

```sh
python -B -m np.research.atlas.square.verify
python -B -m unittest np.tests.test_square_contacts
```

[verify.py](verify.py) checks all 1,098 labelled simple guards with zero
through three helpers, including the one tight copy and two labelled tight
inversions with two helpers. The theorem itself has no helper limit.

All 147 profiles across 49 fixed prefixes enter a deduplicated replay
alongside 512 two-bit clause sets and additional boundary cases. Lean and
Python agree on all 543 distinct inputs, including 38,821 edge positions,
thresholds and 2,240 input trials. The 179 positive trials check both
witness maps. An independent enumerator visits 296,034 cut words on
299 small graphs. A second counter fixes each possible original and gate
prefix, including invalid gate assignments, and counts all maximizing
local words on 250 general inputs. The two test sets overlap.

These checks compare executions on finite inputs. The universal results
are about the Lean definitions. General refinement of Python and prices
for the entire route remain separate obligations.
