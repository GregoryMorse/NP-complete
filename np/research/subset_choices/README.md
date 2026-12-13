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

Fix the incoming bijection to 3SAT. Keep both values of every variable,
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
Only the vertex minimum transfers. On the example above, the exact
Clique has 24 edges while the decision Clique has 27. Either graph
answers the decision question. No minimum on Clique edges follows from
minimizing conflicts. Other packing adapters, globally correlated
choices, reductions that remove variables and different incoming paths
are also outside the comparison.

## Reproduction

Run from the repository root with the checked Lean library built.

```text
python -m np.research.subset_choices.verify
python -m unittest np.tests.test_subset_choices np.tests.test_subset_choices_context
```

The [audit record](../../results/subset-choices-lean.json) covers 55
declarations and compares 310 layouts and 1,510 round trips on 97 inputs.
The [tests](../../tests/test_subset_choices.py) independently enumerate
the accepted selections on 760 raw profiles, including all eight
ternary clauses together. The verifier checks 1,032 inventories on 172
routes, with positive and negative inputs in each mode. Python and Lean
are compared on finite data. The general theorems concern the Lean
definitions. No claim of historical priority is made.
