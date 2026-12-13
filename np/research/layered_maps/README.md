# A directed path can replace the type anchors

The same two DAGs work for **homomorphism**, **subgraph isomorphism** and
**induced subgraph isomorphism**. A finite or binary CSP assignment has one
map in each relation. The opt-in [compiler](routes.py) leaves the registered
[shared-anchor and undirected clique constructions](../../GRAPH_MAPS.md)
available. The direction flag matters.

## Construction and lower bound

Keep the variables followed by the active tables in input order. A table
containing its entire Cartesian product is inactive. The pattern has one
vertex per block. The host has one layer per block, containing a vertex
for each domain value or each allowed tuple. Add every variable-to-table
incidence and every consecutive pair to the pattern, taking their union.
On each selected pair, join every locally compatible pair of candidates.
An incidence checks that the tuple contains that value in the specified
column. Other links allow the whole product.

Every arc increases layer index. An image of the spanning path visits
all layers in order, even under a homomorphism. The images of variables
give an assignment. Its table images must be the unique matching rows.
Conversely, those choices give an induced embedding since only selected
pairs carry edges. The proof uses normalized, duplicate-free tables.

**Comparison class.** Fix the incoming bijection, block order, one pattern
vertex per block, candidates and incidence predicates. Permit any forward
pattern containing the incidences. Require strict increase alone to force
the identity on layer indices, independently of the table contents. On
selected links require all locally compatible pairs. Allow each layer
its own positive number of copies per candidate, independent of all other
choices. The admissible layouts are defined in [LayerGraph.lean](LayerGraph.lean).

If link `i → i+1` is missing, moving rank i up one and keeping the
others fixed preserves strict increase along every remaining arc. Hence
every admissible pattern contains the path. For sufficiency, any strictly
increasing sequence of s elements of `0,…,s−1` is the identity.
[LayerWalk.lean](LayerWalk.lean) proves both directions.
[LayerMinimum.lean](LayerMinimum.lean) injects the required vertices and
arcs into every competing graph. The single-copy construction attains all
four minima simultaneously for decision and exact counts.

This argument leaves other orders, tuple pruning, joint constraints,
different representations and rigidity from the actual host open.
The fixed prefix can dominate the total size. There is no lower bound here
on all reductions or on serialized bit length.

## Counts and strict division

Let s be the block count, bᵢ each block size, D their sum, I the sum of
active arities, J the sum of arity times row count and F the consecutive
pairs that are **not** incidences. Use the order `(n_G,m_G,n_H,m_H)`.

| Contract | Counts | Target maps per source |
|---|---|---:|
| Decision or exact | `(s, I + card(F), D, J + Σ_F bᵢ bⱼ)` | 1 |
| Double layer k | Add `(0,0,bₖ,dₖ)` to the exact vector | 2 |

Here dₖ sums the compatible pair counts of the links incident to k.
For an incidence the count is the number of rows of the table. On F it
is the product of block sizes. In the general formula each vertex term
is multiplied by its layer's copy count and each arc term by the product
at its endpoints. This counts an incidence between consecutive blocks
once. The [arc bijections](LayerSizes.lean) and [size proof](LayerVector.lean)
count arcs of the actual numbered graphs. The output has no loops,
uses directed edges and needs `n_G * max(1, bit_length(n_H−1))` witness bits.

Every strict layout in this class has at least one layer with two or more
copies. Doubling just that layer weakly improves all four counts. Thus
filtering the s candidates gives the complete strict frontier. The
[codecs](LayerReduction.lean) recover both the assignment and the tag.
With no blocks there is a single empty assignment. Exact uses two empty
graphs, strict uses one pattern vertex and two host vertices. For a local
contradiction both use one pattern vertex and an empty host. Lean verifies
the order lower bounds for graphs with no maps or two distinct maps.
The factor-two experiment costs more than the exact graph on satisfiable
inputs. It is only offered on explicit request.

The planner computes the costs before emitting the graph. After table
normalization and activity checks, constructing the incidence lists and
gaps takes linear time in the number of blocks and incidences with
dictionary indexing. Sorting the strict choices takes O(s log s). Edge
generation takes time proportional to the emitted arc count plus indexing
and input scans, followed by the graph library's sorting and deduplication.
The join products can be quadratic.

## Measured examples

| Input | Path, exact | Anchors, exact | Clique, with division |
|---|---|---|---|
| Two Boolean variables, one equality table | (3,3,6,8), 2 maps | (8,12,11,20), 2 maps | (3,3,6,8), 12 maps ÷ 6 |
| Two unconstrained ten-value variables | (2,1,20,100), 100 maps | (7,8,25,44), 100 maps | (2,1,20,100), 200 maps ÷ 2 |

The directed path uses a subset of the clique's block pairs, with the
same compatible pairs at each retained link. Comparing edge counts with
one arc per selected pair of endpoints, the exact version weakly improves
all four counts. The clique remains useful for undirected-only clients.
Anchors can save many arcs when adjacent layers are large.

```python
from np.families.csp import FiniteCSP
from np.research.layered_maps.routes import build, plan, vector

p = FiniteCSP(((0, 1), (0,), tuple(range(5))), ())
assert vector(build(p).target) == (3, 2, 8, 7)
assert plan(p).frontier() == (1, 0)
assert [plan(p).dimensions(i) for i in plan(p).frontier()] == [
    (3, 2, 9, 14), (3, 2, 10, 9)
]
r = build(p, 'induced-subgraph-isomorphism', contract='strict_division', layer=0)
assert r.decode_tagged(r.encode_tagged((1, 0, 3), 1)) == ((1, 0, 3), 1)
```

## Verification

Run `python -Bum np.research.layered_maps.verify` from the repository root
with the audited Lean cache. The [receipt](../../results/layered-maps-lean.json)
records 40 audited declarations. Lean and Python agree on the numbered graphs
and codecs for 41 exact and 98 doubled layouts. The comparison uses homomorphism
for the common graph data. The universal Lean proofs and Python inventories
cover all three relations. The [tests](../../tests/test_layered_maps.py)
include all binary relations for two domains of sizes zero through two,
empty and full tables, inconsistent active tables, reversed and repeated
columns and nonconsecutive labels. Exactly 13 of 76 forward patterns through
four layers are rigid by independent enumeration.

The checker compares all target witnesses against source/tag pairs on 147
registered prefixes, each with a positive and a negative fixture in all
three contracts. Of 294 exact images, 15 use fewer host vertices than the
registered anchors. Six save arcs and nine use more. These fixtures test boundaries. They do not measure solver speed. The [atlas](../../optimality_atlas.json)
counts a pair only when its existing route and the substitution have current
evidence. Python correspondence is finite.
