# Undirected feedback vertex set by incremental connectivity

The encoder reads the original edges in order. For each edge it computes whether both endpoints are retained, then checks whether those endpoints were already connected. It adds the edge to the connectivity relation by taking a snapshot and merging the two endpoint components. Lean proves that the update computes exactly the new walk connectivity. It also proves that an edge insertion preserves the forest property precisely when its endpoints were disconnected before the insertion. The forest predicate requires every retained edge to be a bridge. [Connectivity update](DeletionForestMerge.lean) · [Forest invariant](DeletionForestValidity.lean)

The compiler evaluates the two crossing paths, then their disjunction, the retained-edge conjunction, and the disjunction with previous connectivity. It writes strict upper-triangle entries in the order used by Python. The diagonal is true, and lower entries read the corresponding upper entries. Lean checks the guard and matrix semantics for every step. It composes the graph stage with direct, unary, binary, and inactive budgets. The resulting witness maps are inverses, so the raw deletion count equals the target assignment count for both SAT and 3-SAT. [Circuit](DeletionForestCircuit.lean) · [Witnesses](DeletionForestReach.lean)

## Exact size contribution

Let `(N₀,C₀,L₀,K₀)` be the prepared budget formula's variable count, clause count, literal occurrences, and maximum width. Let `G` count fresh graph gates after folding and memoization. Let `B` be the list of widths of the emitted forest guard clauses in edge order. An edge adds at most one guard. Every emitted guard has width one or two, since deleting every vertex makes its retained-edge literal false and satisfies the guard.

| Destination field | Exact value |
| --- | --- |
| Variables | `N₀ + G` |
| Clauses | `C₀ + 3G + len(B)` |
| Literal occurrences | `L₀ + 7G + sum(B)` |
| Maximum width | `max(K₀, 3 if G>0 else 0, max(B, default=0))` |

For `V` vertices and `M` edges, Lean proves `len(B) ≤ M` and bounds `G` by `M × (1 + 5 × binom(V,2))`. The graph stage preserves the width-three cap when the budget prefix has that cap. This is the upper bound of the implemented schedule. A lower bound on other circuit encodings remains open. [Size theorems](DeletionForestShape.lean)

## Replay and scope

Run `python -m np.research.graph_deletion.verify_forest_reach_cnf` after building the pinned Lean project. The replay compares full signed clause tapes, size parameters, and the two witness maps. It exercises every simple undirected graph through four vertices, larger rings, a path, two triangles sharing a vertex, and budgets at and beyond the number of available deletion slots. The raw witness oracle checks acyclicity by peeling vertices of degree at most one.

The audit checked 74 Lean declarations, 100 complete raw witness sets, 33 complete target witness sets, and 888 witness round trips. It exercised 41 profiles through the production constructor. Peak job memory was 971 MB. All 11 graph-deletion encoding tests passed. [Audit](../../results/graph-deletion-forest-reach-lean.json)

The proof covers the selected forest reachability branch. The automatic selector and shortcuts at the public entry point are separate from this branch. [Width-three proofs](REACH_WIDTH.md) · [Bounded cycle enumeration](CYCLE_SEARCH_CNF.md)
