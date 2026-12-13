# Three ways to turn clause choices into graph witnesses

For one positive ternary clause on three variables, the existing S01 map
uses seven vertices for its satisfying tuples. We can retain all three
variable pairs and replace those seven vertices with three. Choosing a
literal is enough for decision. Choosing the **first** true literal makes
the choice unique.

| Independent Set on this input | Total vertices | Distinct edges | Threshold | Accepted sets |
|---|---:|---:|---:|---:|
| Registered S01 | 13 | 45 | 4 | 7 |
| Any true literal | 9 | 9 | 4 | 12 |
| First true literal | 9 | 12 | 4 | 7 |
| First true and one free bit | 11 | 13 | 5 | 14 |

The [opt-in compiler](routes.py) leaves S01 unchanged. To recover counts,
use exact mode or an explicit tag. The decision graph admits one, two or
three extensions depending on the assignment. No fixed divisor works.

```python
from np.model import CNF
from np.reductions import encode_with_tag, decode_with_tag, recover_count
from np.research.subset_choices.routes import build

p = CNF(3, ((1, 2, 3),))
r = build(p, 'independent-set', contract='strict_division')
x = (False, True, True)
y = encode_with_tag(r, x, 1)
assert decode_with_tag(r, y) == (x, 1)
assert recover_count(r, 14) == 7
```

## What is optimized

Fix the incoming bijection to 3SAT, or start with an arbitrary-width SAT formula. Keep both values of every variable,
including unused variables. Delete tautologies and repeated literals and
clauses, using the same order as S01. Each variable pair and each private
clause block is a clique. A choice vertex specifies a partial assignment
to its clause. It conflicts with exactly the inconsistent variable values.
The threshold requires one vertex per block. No edges run between
different clause blocks. Each clause must realize OR on **every** local
word, even ones that other clauses would rule out.

The [graph proof](ChoiceGraph.lean) works for any conflict relation between
bit values and block choices. [Specializing to signed literals](ChoiceSAT.lean)
gives the witness maps. [Counting distinct edges](ChoiceCounts.lean) and
[proving the pin counts](ChoiceSizes.lean) connect the earlier
[local OR bounds](../local_clause_graphs/README.md) to actual graphs.
The [competitor construction](ChoiceMinimum.lean) allows arbitrarily many
rows, repeated rows and unspecified coordinates.

Let \(n\) be the number of variables, \(s\) the number of surviving clauses
and \(d_j\) their widths. Without an empty clause the tight vectors are

| Contract | Vertices \(V\) | Edges \(E\) | Threshold \(K\) |
|---|---:|---:|---:|
| Decision | \(2n+\sum d_j\) | \(n+\sum \binom{d_j+1}{2}\) | \(n+s\) |
| Exact | \(2n+\sum d_j\) | \(n+\sum d_j^2\) | \(n+s\) |
| Strict, detached tag | \(V_{exact}+2\) | \(E_{exact}+1\) | \(K_{exact}+1\) |
| Strict, duplicate a unit choice | \(V_{exact}+1\) | \(E_{exact}+2\) | \(K_{exact}\) |

The fixed empty-clause branch emits \((0,0,1)\). It has no witnesses,
including under divisor two. The empty conjunction still represents all
\(2^n\) assignments. Adding the free bit gives \(2^{n+1}\) witnesses.

## Why the two strict costs are enough

Every word with only one true literal forces a different choice vertex.
For exact covers, each word with two true literals forces at least one
additional false pin on the corresponding singleton choices. First true
pays precisely once for each pair.

* A disjoint tag component must have at least two maximum independent
  sets. Even two distinct maximal independent sets force an edge and its
  two endpoints. A single edge meets both bounds. Raising the threshold
  by one ensures it cannot absorb a missing choice in the formula.
* For internal tags, allow any positive uniform multiplicity per clause.
  If a width-\(d\) clause has multiplicity at least two, it costs at least
  \(d\) more vertices and at least two more edges than exact. Other
  clauses cannot compensate. For \(d\ge 2\), the free pair is at least
  as small in vertices and strictly smaller in edges.
* A unit clause can carry the tag in two identical choices. Their
  mutual edge and one extra pin cost two edges. This realizes the
  remaining nondominated point. Pass `unit=i` to select the zero-based
  normalized unit clause. [The cloning proof](ChoiceUnit.lean) applies
  to any one-choice block with arbitrary external incidences.

Thus [the tradeoff](ChoiceTradeoff.lean) compares uniform local covers
or an independent maximum-set tag on an exact cover. Both strict
constructions have divisor two. They are useful for comparing counting
contracts. Exact remains smaller on the conflict graph.

## Four destinations and scope

[Adapter and counting proofs](ChoiceRoutes.lean) apply after any certified
bijective prefix. Vertex Cover uses the same graph with threshold \(V-K\)
and negates the witness. The fixed edge-incidence Set Packing adapter
has \(V\) indexed sets, \(E\) elements, \(2E\) incidences and threshold
\(K\). The vertex and conflict minima transfer to these coordinates.

Clique has \(V\) vertices, \(\binom V2-E\) edges and threshold \(K\).
Complementation reverses the comparison of edge counts at fixed order.
The separate [Clique lower bound](CliqueGlobal.lean) makes first true
optimal even for decision. The compiler uses it for both contracts.
In the example above the Clique has 24 edges. The complement of the
ordinary decision graph would have 27.

## Minimizing Clique edges

Consider a partial assignment on a width-\(d\) clause. Let \(S,D\)
count accepted local words with one and two true literals respectively.
If it has \(u\) unspecified coordinates, its vertex has exactly
\(B+u\) neighbors in the variable blocks, with \(B=2n-d\).
[The weight proof](CliqueWeights.lean) shows \(BS+D\le B+u\).
A choice accepting a singleton can accept a pair only by leaving the
other coordinate free. Otherwise every accepted pair still contains
a fixed positive literal and there are at most \(d\le B\) such pairs.

[Summation](CliqueLocal.lean) forces at least \(dB+\binom d2\)
variable edges for decision or exact counting, even with extra choice
vertices. Multiply by \(c\) for local multiplicity \(c\). The
first-true construction meets that bound. The complete links between
clause blocks increase monotonically with their sizes.

[Copying a block](ChoiceCopies.lean) works for any number of copies per
choice, uniform within each block. The ordinary witnesses are precisely
source solutions paired with one tag for each block. For strict division
[the compiler](CliqueCompiler.lean) uses one binary tag. Duplicating the
choices of one width-\(d\) clause adds \(d\) vertices and
\(dV-(3d^2+d)/2\) Clique edges. Larger multiplicities and multiple
duplicated blocks cannot improve both costs. The increment increases
strictly with \(d\) on the feasible range \(3d\le V\). This leaves
one shortest clause and the free pair, which adds two vertices and
\(2V\) edges. A detached tag of at least two vertices must join every
vertex of the original graph and cannot do better.

| Shortest normalized width | Minimum vertices | Minimum edges |
|---|---|---|
| 1 or 2 | Duplicate shortest block | Duplicate shortest block |
| 3 | Free pair | Duplicate shortest block if \(V<15\), else free pair |
| 4 | Free pair | Duplicate shortest block if \(V<13\), else free pair |
| At least 5, or no clauses | Free pair | Free pair |

The [thresholds](CliqueFrontier.lean) are proved for arbitrary widths.
The [selector](CliqueSelect.lean) keeps a single representative of each
nondominated cost, preferring fewer vertices on edge ties. The fixed
impossible branch still takes precedence if an empty clause survives.
For one positive ternary clause the two strict endpoint vectors
\((V,E,K)\) are \((11,42,5)\) and \((12,36,4)\). Both count 14
witnesses. The code below starts with the same \(p\) as above.

```python
from np.research.subset_choices.routes import clique_frontier, vector

assert clique_frontier(p) == (None, 0)  # Free pair, then clause zero
small = build(p, 'clique', contract='strict_division')
sparse = build(p, 'clique', contract='strict_division', edges_first=True)
assert vector(small.target) == (11, 42, 5)
assert vector(sparse.target) == (12, 36, 4)
wide = build(CNF(4, ((1, -2, 3, 4),)), 'clique', source_id='sat')
assert wide.target.graph.nvertices == 12
```

With `source_id='sat'`, the opt-in compiler handles arbitrary widths
directly. The atlas still measures the original fixed incoming prefixes.
Other packing adapters, globally correlated choices, reductions that
remove variables and different incoming paths are outside the comparison.

## Reproduction

Run from the repository root with the checked Lean library built.

```text
python -m np.research.subset_choices.verify
python -m unittest np.tests.test_subset_choices np.tests.test_subset_choices_context np.tests.test_clique_choices
```

The [audit record](../../results/subset-choices-lean.json) covers 104
declarations. The replay compares 310 conflict graphs and 1,510 round
trips on 97 inputs, plus 339 Clique outputs and 3,375 round trips on
113 inputs. The [Clique tests](../../tests/test_clique_choices.py) check
all 9,330 zero-rejecting cubes through width eight and every subset of
the eight signed ternary clauses.
The [tests](../../tests/test_subset_choices.py) independently enumerate
the accepted selections on 760 raw profiles, including all eight
ternary clauses together. The verifier checks 1,032 inventories on 172
routes, with positive and negative inputs in each mode. It repeats 88
inventories for the second preference on all 44 Clique routes. Python and Lean
are compared on finite data. The general theorems concern the Lean
definitions. No claim of historical priority is made.
