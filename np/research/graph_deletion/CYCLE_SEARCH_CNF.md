# Bounded cycle enumeration for graph-deletion CNF

The search examines one incident arc per work item. Descending schedules the new endpoint's outgoing arcs ahead of the sibling arc requests. Lean proves that flattening the pending requests preserves the behavior of adjacency iterators on a stack, including popping exhausted iterators without charging for an arc examination. A completion certificate records the exact examination count and emitted rows. Fuel equal to the count succeeds. Smaller fuel returns an empty option, discarding all rows accumulated before exhaustion. The cutoff is `max(64, 4(V+M+1)²)`. [Cutoff proof](DeletionBoundedSearch.lean) · [Iterator stack](DeletionCycleStack.lean) · [Graph adapter](DeletionCycleGraph.lean)

For each completed scan, Lean identifies the output with the qualifying simple cycle supports. The path starts at its least-numbered vertex, visits other vertices once, follows incident arcs, and closes at the start. The minimum length is two in directed graphs and three in undirected graphs. The odd-cycle mode additionally requires odd length. Arc deletion emits the original arc indices. The other three modes emit vertex indices. [Enumeration proof](DeletionCycleSearch.lean)

The compiler sorts each support, removes duplicate rows, and sorts the remaining rows by length and then lexicographically. When an earlier retained support is contained in a later one, the earlier positive clause implies the later clause. Lean proves that the retained rows form an antichain, and that hitting them is equivalent to hitting every qualifying cycle. The cycle stage has an identity witness map on deletion bits.

For `s` deletion slots and retained row family `A`, the graph-stage dimensions are `N=s`, `C=|A|`, `L=Σ(r∈A)|r|`, and `K=max(r∈A)|r|`, with zero width for an empty family. The examination limit bounds `C` and `L ≤ s × max(64, 4(V+M+1)²)`. Lean proves simultaneous minima for `C`, `L`, and `K` among all equivalent CNFs on the fixed deletion slots that must classify every deletion mask. The standalone graph stage provides these minima before a budget is attached. [Pruning proof](DeletionCyclePrune.lean) · [CNF and minima](DeletionCycleCNF.lean)

## Attaching the deletion budget

The direct budget and the inactive budget use the original slots without a reserved constant variable. The active unary and binary budgets supply a functional prefix, and the cycle clauses are appended using the original slot indices. Lean proves a witness bijection for both paths, including the width-three compilation. A target assignment is determined by its deletion mask, and the masks meet both the budget and the cycle clauses. [Budget composition](DeletionCycleAttach.lean)

Let `R` be the list of widths of the rows to append. With an active unary or binary budget, `R` contains the cycle widths, and `(N₀,C₀,L₀,K₀)` describes the prepared budget. With a direct or inactive budget, start from `(s,0,0,0)` and include the `binom(s,k+1)` budget rows of width `k+1` in `R`, ahead of the cycle rows. The binomial coefficient is zero for an inactive budget. Let `G=Σ(d∈R)max(d−3,0)` for 3-SAT and zero for SAT. Each prefix gate uses one new variable, adds three clauses, and adds six net literal occurrences. Write `W=max(R, default=0)`.

| Destination field | Exact value |
| --- | --- |
| Variables | `N₀+G` |
| Clauses | `C₀+len(R)+3G` |
| Literal occurrences | `L₀+sum(R)+6G` |
| Maximum width | `max(K₀,min(3,W))` for 3-SAT and `max(K₀,W)` for SAT |

## Equivalence with reachability

Lean uses one labeled walk representation for all four graph-deletion problems. When a closed walk repeats a vertex, cutting at the repetition gives two shorter closed walks. For odd length, one of the shorter walks is odd. A shortest qualifying walk has no repeated vertex before it closes, and rotation puts its least-numbered vertex first. The labels survive shortening and rotation, so arc deletion still uses the original arc IDs. [Walk words](DeletionWalkWords.lean) · [Cycle extraction](DeletionSimpleCycle.lean) · [Deletion masks](DeletionCycleMasks.lean)

- Directed vertex and arc deletion use the same closed-walk proof. The retained endpoints or retained arc IDs determine which edges can participate. [Directed bridge](DeletionDirectedCycleBridge.lean)
- Odd-cycle transversal projects paths between opposite ports into odd closed walks. Conversely, lifting an odd closed walk flips the port bit and reaches the opposite port. [Odd-cycle bridge](DeletionParityCycleBridge.lean)
- Undirected feedback vertex set uses the bridge characterization of a forest. In a simple cycle, removing its closing edge leaves a path between its endpoints. Conversely, a shortest bypass around a retained edge is simple and can be closed by that edge. [Forest bridge](DeletionForestCycleBridge.lean)

For loopless graphs these arguments show that hitting every qualifying cycle is equivalent to the corresponding reachability condition, for each deletion mask. When enumeration finishes, Lean constructs a bijection between the ordinary SAT assignments of the two encoders by decoding and re-encoding the same deletion mask. The result includes SAT and 3-SAT and composes with any supported fixed budget.

## Replay and scope

Run `python -m np.research.graph_deletion.verify_cycle_search`. The replay compares the exact row order and cutoff with Python. A separate permutation inventory counts arc examinations. Complete cases are checked over all raw deletion masks against an independent graph oracle. Dense cases exercise the production reachability fallback.

The audit checked 82 Lean declarations and 300 profiles. It enumerated all raw masks on the 296 completed profiles and verified the reachability fallback on all four cutoff profiles. Peak job memory was 930 MB. All 11 graph-deletion encoding tests passed. [Audit](../../results/graph-deletion-cycle-search-lean.json)

Run `python -m np.research.graph_deletion.verify_cycle_attach` to replay the budget composition. The audit checked 15 Lean declarations, signed clause tapes on 152 production profiles, 3,272 witness round trips, and 104 complete SAT witness sets. The size equations matched Python on all 152 profiles. Peak job memory was 973 MB. [Budget audit](../../results/graph-deletion-cycle-attach-lean.json)

Automatic recipe selection and public-entry shortcuts remain separate obligations.
