# Packing unused SAT bits into graph deletions

Two unused variables have four assignments. In Feedback Vertex Set (FVS)
the four single-vertex deletions of a square encode these assignments
exactly. Compared with two separate diamonds this saves four vertices,
six edges and one unit of budget. For Odd Cycle Transversal (OCT) a
square would allow the empty cut. Use two 5-cycles sharing a path on
four vertices instead. The four vertices of that path are precisely the
successful singleton cuts.

The [Python implementation](routes.py) is an opt-in replacement for the
last GD02 step of a bijective route into a deletion problem. It preserves
the prefix. The registered GD02 implementations remain available.

```python
from np.model import CNF
from np.research.deletion_choices.routes import FVS, build, counting_frontier
from np.reductions import count_factor, recover_count
from np.families.deletions import brute

p = CNF(1, ())
for r in counting_frontier(p, FVS):
    raw = len(list(brute(r.target)))
    print(len(r.target.graph.edges), raw, count_factor(r), recover_count(r, raw))
# 5 2 1 2
# 4 4 2 2
```

Use `build(p, kind, contract=...)` for a specific contract or
`through_prefix(prefix, kind, contract=...)` for a fixed bijective 3SAT
prefix. The contracts are `decision`, `exact` and `strict_division`.
`counting_frontier` retains exact and offers division only for a saving
in graph order or edge count. This happens for FVS with one free bit.
Decision drops the bits and fills them with false when decoding.

## What is optimal

Fix the kernel on the used SAT variables. A successful kernel cut must
cost at least its budget K. Competitors may append any number of disjoint
simple graphs, with no edges between blocks. Each block fails with no
deletion and has r ≥ 2 successful singleton deletions. A one-choice
block can always be omitted. Add one unit of budget per block. The
budget forces every block to pay exactly one and the kernel to pay K.

For exact counting the product of the r values must be 2^A. For strict
division it must be d times 2^A for **any integer d > 1**. This product
is a structural requirement even on zero-count kernels. An explicit
empty clause uses the separate constant false graph. Decision requires
no extra graph. The objectives are the added vertex and edge counts,
minimized simultaneously. The theorem leaves open reductions that
redesign the kernel, mix components or spend multiple cuts per block.
It also leaves tradeoffs with the deletion budget open.

### Single block

Every successful singleton must lie on every forbidden cycle. Hence
each cycle has at least r vertices and r edges, including when the slots
are arcs. A directed r-cycle attains both bounds in directed FVS and
directed Feedback Arc Set (FAS). For FVS the same holds for r ≥ 3.
For OCT it holds for odd r ≥ 3.

For FVS with r = 2 or OCT with even r, every forbidden cycle has length
at least r+1. Pick a vertex of one such cycle outside the successful
slots. Another obstruction avoids that vertex, since deleting it fails.
That obstruction needs at least r+1 vertices and edges, and excludes
both incident edges of the first cycle at the chosen vertex. Hence the
two lower bounds are r+2 and r+3. Join each end of an r-vertex path to
two new vertices to attain both. For even r, the two long cycles are odd.
Their intersection consists of the r path vertices. The extra 4-cycle
is even. At r = 2 the graph is a diamond and the shared edge's endpoints
also destroy every cycle under the FVS rule.

[Incidence.lean](Incidence.lean) proves the lower bound given the simple
cycle incidence data, including distinct incident edges, endpoints and
the intersection of successful slots. [Physical.lean](Physical.lean)
checks every emitted graph by complete cycle search inside Lean. It
connects this computation to the existing `Eligible` cycle predicate.
The 16 cases cover four kinds and r in {2,3,4,8}.

### Arbitrarily many blocks

[Choices.lean](Choices.lean) decomposes every radix into a power of two
and an odd factor. A subadditive lower bound depends on the total
exponent and whether the odd factor exceeds one. A strict product
either increases the exponent or has a nontrivial odd factor. FVS at
exact product two has a separate edge lower bound because doubling
that product can *save* an edge. [Plan.lean](Plan.lean) gives matching
constructions for every A. No limit on the competing radix, block
count or divisor enters the proof.

Write E(A) for the exact addition to (vertices, edges) and B(A) for the
number of components of the displayed construction. Set h = A mod 2.

| Problem | E(A) | B(A) |
| --- | --- | --- |
| Directed FVS or FAS | (2A, 2A) | ceil(A/2) |
| FVS | (2A+2h, 2A+2h+[A=1]) | max([A=1], floor(A/2)) |
| OCT | (3A+h, ceil(7A/2)+[A=1]) | max([A=1], floor(A/2)) |

Take pairs of bits as radix four. For an odd bit count, directed
problems retain a two-way choice. Undirected problems combine three
bits into radix eight if possible. The lone bit uses the diamond.
The empty product costs zero. For strict counting on undirected graphs
with even A append a triangle to the exact plan, adding (3,3) and one
block with divisor three. All other strict cases use the exact plan
for A+1 with divisor two. The strict result compares all divisors
within the strict class, even where an exact graph is cheaper.

## Complete size and witness maps

Normalize clauses by removing tautologies, repeated literals and
repeated rows. Let n be the number of used variables, A the remaining
declared count, and u, b, t the counts of normalized rows of widths
1, 2 and 3. If an empty row remains, return (0,0,−1). Otherwise put

```text
N = 2n + u + 3b + 7t
M =  n + u + 9b + 42t
K =  n     + 2b + 6t
```

The [GD02 kernel](../../GRAPH_DELETION.md) gives (N,2M,K) for directed
FVS, (2N,N+2M,K) for FAS and (N+M,3M,K) for FVS and OCT. Add the
chosen vertex, edge and block counts to get (v,m,k). The Boolean
witness length L is m for FAS and v otherwise. Vertex and slot ID
widths are max(1,bit_length(v−1)) and max(1,bit_length(L−1)).
Endpoints consume twice m times the vertex width. The only integer
payload is k with the repository's signed width. These are simple
loopless graphs with at-most budgets and ordinary labelled witnesses.
The new graph consists of the unchanged used-variable kernel and O(A)
additional vertices and edges. The witness arithmetic uses O(A+1)-bit
integers.

Order the free variables by original index, least significant first.
Add tag × 2^A to their rank, then repeatedly divide by the next
radix. Delete the slot given by the remainder. For FAS the canonical
sorted arc order agrees with component order. Reverse the calculation
to recover the bits and tag. [CutWords.lean](CutWords.lean) proves the
bijection for lists of local cuts, the budget split, multiplication
and division of counts. The source split specializes to nonempty CNF
support and to unconstrained assignments. The kernel proof is a
parameter to this composition. Extraction, physical flattening and
arbitrary Python equivalence remain separate obligations.

## Verification

Run `python -Bum np.research.deletion_choices.verify` from the repository
root with the pinned Lean library built. The [receipt](../../results/deletion-choices-lean.json)
records 37 audited declarations and replayed 112 profiles including
3,230 tagged or exact words. The graph census checks 76,068 graph and
problem combinations, exhausting labelled simple directed graphs
through four vertices and undirected graphs through six.

The 526 source fixtures include all 256 subformulas of the eight signed
ternary clauses on three variables and all subformulas of the eight
unary and binary clauses on two variables. Across 6,312 checks, 998
exhausted the raw target budget. Across 192 direct and composed paths
tested on positive and negative boundaries in all three modes, 1,111 of
1,152 checks exhausted the raw target budget. The raw cutoff is 10,000
budget-feasible masks, computed before checking cycles.

All 7,464 checks compare complete target witness inventories with the
images of the source words. Above the cutoff the verifier takes proposed
block widths as hints, checks that no edge crosses the cuts and reads
each component from the actual emitted graph. It verifies that no block
allows an empty deletion. It enumerates the kernel with brute force or
a [checked cover view](../../families/deletion_views.py), checking the
budget is tight for every solution. Thus the Cartesian product of these
inventories with the enumerated one-cut masks exhausts the target.
This second check can detect extra preimages even when every individual
round trip passes.
