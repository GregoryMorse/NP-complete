# Directed feedback deletion by reachability

Lean verifies the reachability branch for directed feedback vertex set and directed feedback arc set. The first initializes each arc with the conjunction of its two retained endpoint bits. The second reads the retained bit of that arc in the original order. The Warshall compiler takes a snapshot before each pivot and writes the new matrix in row-major order. [Arc initialization](DeletionDirectedInit.lean) · [Warshall compiler](DeletionWarshallCircuit.lean)

The closure proof starts with ordinary nonempty directed walks. A pivot preserves all earlier reachability and closes the relation under concatenation at that pivot. Every final true entry denotes a walk, and every walk gives a final true entry. Requiring the final diagonal to be false enforces acyclicity, including when a cycle uses the last available pivot. [Walk semantics](DeletionWarshall.lean)

The vertex and arc encoders preserve every raw deletion witness. They retain exactly the original deletion inputs and compute each auxiliary bit through its full gate definition. The proof composes with each fixed budget encoding and the inactive budget. For 3-SAT, any wide budget clause is narrowed before initializing the graph. The prefix OR gates preserve their input order and stay outside the gate cache, as in the Python constructor. [Witness bijections](DeletionDirectedReach.lean) · [Budget composition](DeletionReachBudget.lean) · [Inline prefix](DeletionInlinePrefix.lean)

## Exact size contribution

Let `V` be the vertex count and `M` the arc count. Let `(N₀,C₀,L₀,K₀)` be the prepared budget formula’s variable count, clause count, literal occurrences, and maximum width, including the fixed false bit. Let `G` count fresh gates during graph initialization and the Warshall passes. Let `D` be the number of diagonal assertions that survive constant folding. Each new gate contributes rows of widths three, two, and two. Each surviving diagonal assertion is a unit clause, since deleting every slot leaves an empty relation. [Size theorem](DeletionDirectedShape.lean)

| Destination field | Exact value |
| --- | --- |
| Variables | `N₀ + G` |
| Clauses | `C₀ + 3G + D` |
| Literal occurrences | `L₀ + 7G + D` |
| Maximum width | `max(K₀, 3 if G>0 else 0, 1 if D>0 else 0)` |

Lean proves `D ≤ V` and bounds `G` by `2V³ + M` for vertex deletion and `2V³` for arc deletion. Actual gate counts come from the folding and cache-miss recurrence. The graph stage preserves the width cap of a width-three budget formula. Size minima over competing reachability encodings remain open.

## Replay and scope

Run `python -m np.research.graph_deletion.verify_directed_reach_cnf` after building the pinned `np/formal` project. The replay compares complete signed clause tapes, sizes, and both witness maps using every loopless digraph through three vertices, plus larger rings and joined cycles. It checks the production entry point when the nonconstant directed reachability branch is selected. The 17-arc case checks wide binary-budget clauses and the resulting auxiliary variable positions. A separate graph traversal supplies the raw witness oracle. [Audit](../../results/graph-deletion-directed-reach-lean.json)

The recorded run checks 124 Lean declarations and 187 profiles, including 114 through the production entry point. It compares 185 complete raw witness sets, 82 complete target witness sets, and 816 witness round trips. Peak job memory was 973 MB. All 11 graph-deletion encoding tests passed.

The proof takes the budget mode and the decision to use reachability as inputs. The automatic selector is a separate obligation. [Width-three proofs](REACH_WIDTH.md) · [Cycle enumeration and equivalence](CYCLE_SEARCH_CNF.md) · [Parity reachability](PARITY_REACH_CNF.md) · [Forest reachability](FOREST_REACH_CNF.md)
