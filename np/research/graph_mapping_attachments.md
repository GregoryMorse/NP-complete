# Exact graph maps with shared anchors

The ordered two-attachment class uses a directed anchor path with `A` vertices. Each of the `n` variable blocks and `c` active table blocks has a distinct pair of anchors `(a,b)`, with `b-a ≥ 3`. Every variable start precedes every table start. Blocks can share a start or finish if their pairs differ. The pattern and host use the same pairs. The other arcs are the variable-to-table incidences, which enforce the original allowed tuples on the host side.

## Minimum anchor order

Write `T(x)=x(x+1)/2` and let `τ(y)` be the least nonnegative integer `x` for which `T(x) ≥ y`. For `D=A-3`, start `i` has `D-i` possible finishes. With a cut after the first `h` starts, the variables have `T(D)-T(D-h)` possible pairs and the tables have `T(D-h)`.

Set `r=τ(c)`. Feasibility requires `D-h ≥ r`, so the variable capacity is at most `T(D)-T(r)`. Taking `h=D-r` attains that bound and leaves `T(r) ≥ c` table pairs. Thus the minimum is

```text
A = 3 + τ(n + T(τ(c)))
```

Taking distinct pairs in the two regions attains the bound. The original layout with `A=n+c+3` is feasible in this class, so the new order is at most that value. On three variables and one active table it is six, saving one vertex and one edge in each output graph. The anchor order grows as `O(sqrt(n+c)+1)`, since `T(r)<c+r` when `c>0`.

## Witness argument

Give each anchor its path index as level and each ordinary vertex the level `a+1` at its start. All arcs increase level. Every ordinary-to-anchor arc increases it by at least two. The image of the length-`A-1` anchor path under any homomorphism must traverse every level in order. It starts and ends at anchors and cannot exit from an ordinary vertex. Therefore it stays on the anchor path and fixes each anchor.

An ordinary vertex of block `(a,b)` maps to the middle of a two-arc walk from anchor `a` to anchor `b`. An all-anchor walk of length two cannot cross the gap. The intermediate candidate's attachment pair must equal `(a,b)`, forcing the correct block. For a given consistent assignment, each active table has a unique matching tuple. Conversely, the chosen values and tuples, together with the fixed anchors, give a mapping. The disjoint blocks make it injective. The selected images have exactly the anchor, attachment and incidence arcs of the pattern, which also gives induced preservation.

## Destination sizes

Let `s=n+c`, `d=sum(domain sizes)+sum(active table row counts)`, `I=sum(active scope sizes)`, and `J=sum(active scope size × row count)`. In the active spine branch the destination fields are

| Field | Formula |
|---|---|
| `n_G` | `A+s` |
| `m_G` | `A-1+2s+I` |
| `n_H` | `A+d` |
| `m_H` | `A-1+2d+J` |

The minimum `A` simultaneously minimizes all four counts within this class. The proof uses separated start regions and a gap of at least three. The six registered `GM05E` adapters use this layout. Incidence-dependent start order, alternate attachment schemes and broader Pareto optimality remain open.

The reference replay independently enumerates feasible cuts across 1,089 order profiles. It checks complete source and target model sets across 783 graph profiles, including all ternary Boolean tables in all three mapping modes. Of those, 768 reduce all four graph counts. [Replay](graph_mapping_attachments.py).

Lean 4.35.0 checks the capacity inequality, attainment, and the integer square-root formula for `τ`. The layout theorem derives a feasible cut from any separated placement and proves the lower bound against that placement. The emitted adjacency has the typed witness bijection in all three modes, including the finite and binary CSP entry points. The active size theorem counts the actual arcs by splitting them into path arcs, candidate attachments and table incidences. Each scoped row and column supplies exactly one host incidence arc. Separate theorems give the exact outputs for a local contradiction and for zero or one active block. [Minimum layout](../formal/NPFormal/GraphMap/OrderedAttachments.lean), [graph and witness maps](../formal/NPFormal/GraphMap/OrderedGraphMap.lean), [closed size vector](../formal/NPFormal/GraphMap/OrderedGraphSizes.lean).

The canonical verifier compares 1,977 registered adapter instances across 587 source profiles. It checks 6,306 witness round trips and complete model sets via the Python graph solver, including 357 unsatisfiable adapter instances. The shared layout reduces all four graph counts on 1,926 adapter instances. Machine-time bounds remain open. [Canonical verifier](../formal/verify.py), [earlier standalone candidate audit](ordered_anchors/verification.json).

The shared-anchor adapter is the final step of 39 registered compositions. Across their 192 replay profiles it reduces all four endpoint counts on 66 profiles, including at least one for every one of the 39 routes. The largest sample saves 127 vertices and 127 edges in each graph. The preceding steps are the same in each comparison. [Route size replay](ordered_anchors/compare_routes.py).

## Exact versus factorial counts

Use four Boolean variables with one equality table on each of the six unordered pairs. Both all-zero and all-one assignments satisfy the CSP. The shared layout uses seven anchors and has fewer edges than the factorial variant in both graphs. The factorial variant has fewer vertices in both graphs and recovers the same source count by dividing 7,257,600 by `10!`.

| Construction | `n_G` | `m_G` | `n_H` | `m_H` | Raw model count |
|---|---:|---:|---:|---:|---:|
| Former indexed exact layout | 23 | 44 | 33 | 76 | 2 |
| Registered shared-anchor layout | 17 | 38 | 27 | 70 | 2 |
| Factorial variant | 10 | 45 | 20 | 156 | 7,257,600 |

For the factorial layout, let `b_i` range over the domain sizes and the active table row counts, `D=Σ_i b_i`, and `s` be the number of blocks. The pattern is an `s`-clique and the host has `D` vertices. The pattern has `s(s−1)/2` edges. The host starts with `(D²−Σ_i b_i²)/2` cross-block pairs and drops exactly `Σ_t r_t Σ_{v∈scope(t)} (d_v−1)` pairs, where `r_t` counts rows and `d_v` is the domain size. In each scoped column and row, the row value retains one host edge. A local contradiction emits `(1,0,0,0)` with divisor one.

The symbolic Lean proof applies to all three graph-mapping modes and both CSP input types. In the active spine branch the shared-anchor exact layout has strictly more vertices in both graphs, so the factorial output is componentwise smaller exactly when both of its edge counts are no larger. The canonical graph-map replay compares the four fields on 1,977 registered adapter instances across 587 source profiles. [Factorial size and comparison theorems](../formal/NPFormal/GraphMap/CompactEdgeArithmetic.lean), [earlier focused audit](compact_graph_edges/verification.json).

## Prior work

Bulin, Delic, Jackson and Niven give a logspace equivalence between fixed-template relational CSPs and fixed-template digraph CSPs. Their use of typed connecting paths is related to the attachment idea. Publication priority for this two-input, count-preserving anchor bound remains open. [On the reduction of the CSP dichotomy conjecture to digraphs](https://arxiv.org/abs/1305.2039).
