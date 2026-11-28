# Odd-cycle transversal by parity reachability

The reachability encoder replaces each vertex `v` with ports `2v` and `2v+1`. It computes a single retained-endpoint gate per original edge and shares that gate between the two connections that flip parity. Lean proves that the retained graph is bipartite exactly when no vertex's two ports are connected. In one direction, a coloring fixes the invariant that the vertex color XOR the port parity is constant along a walk. In the other, a common root for each component fixes one reachable parity at each vertex and therefore a consistent coloring. [Parity walk proof](DeletionParityWalk.lean) · [Edge initialization](DeletionParityGraph.lean)

The symmetric Warshall pass writes each strict upper-triangle cell in the order used by Python. The lower triangle reads the corresponding upper entry, and the diagonal is true. Lean proves that this computes the same walk closure as the full matrix. The final assertions prohibit connecting each pair of opposite ports. A coloring serves only to prove the source predicate. Target assignments contain the raw deletion mask and uniquely determined circuit bits. The witness maps are inverse for each fixed direct, unary, or binary budget encoder, including an inactive budget. [Symmetric closure](DeletionSymmetricClosure.lean) · [Witness bijection](DeletionParityReach.lean)

## Exact size contribution

Let `(N₀,C₀,L₀,K₀)` be the prepared budget formula's variable count, clause count, literal occurrences, and maximum width. Let `G` count fresh graph gates after folding and memoization, and let `D` count the final port-pair assertions that survive normalization. Deleting every vertex disconnects all port pairs. This proves that none of the final assertions can become an empty clause, so every surviving assertion contributes one literal.

| Destination field | Exact value |
| --- | --- |
| Variables | `N₀ + G` |
| Clauses | `C₀ + 3G + D` |
| Literal occurrences | `L₀ + 7G + D` |
| Maximum width | `max(K₀, 3 if G>0 else 0, 1 if D>0 else 0)` |

For `V` original vertices and `M` edges, `D ≤ V`. At most one gate is requested per edge and two per strict upper-triangle cell per pivot, giving `G ≤ M + (2V)²(2V−1)`. The graph stage preserves a width-three budget prefix. The size formulas refer to this constructor. Minimizing gates or clauses among other encodings remains an open optimality obligation. [Size proof](DeletionParityShape.lean)

## Replay and scope

Run `python -m np.research.graph_deletion.verify_parity_reach_cnf` after building the pinned `np/formal` project. The audit compares signed clause tapes, destination parameters, and both witness maps. It enumerates every loopless undirected graph through four vertices and includes larger even and odd rings, joined and disjoint triangles, and inactive budgets. A separate traversal checks the raw masks. Small SAT targets are also enumerated independently.

The recorded audit checks 69 Lean declarations and 101 complete raw witness sets. It checks 36 profiles through the production constructor, 25 complete target witness sets, and 961 witness round trips. Peak job memory was 970 MB. [Audit](../../results/graph-deletion-parity-reach-lean.json)

The proof covers the selected parity reachability branch for SAT and 3-SAT. The automatic selector is a separate obligation. [Width-three proofs](REACH_WIDTH.md) · [Forest reachability](FOREST_REACH_CNF.md) · [Odd-cycle enumeration and equivalence](CYCLE_SEARCH_CNF.md)
