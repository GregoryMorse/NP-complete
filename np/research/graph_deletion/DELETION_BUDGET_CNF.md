# Direct and unary deletion budgets

The fallback compiler uses Boolean inputs for the original deletion slots. Lean now verifies the direct subset clauses and the unary prefix counter over those slots. Each admissible input has exactly one extension to a satisfying assignment, and decoding reads the original slots. The same proofs apply when the compiler appends positive clauses requiring specified sets of slots to be hit. The verified width-three compiler extends long rows without changing any count. [Direct codec](DeletionDirectBudget.lean) · [Unary codec](DeletionUnaryBudget.lean) · [Positive-row composition](DeletionBudgetAttach.lean)

## Direct subset clauses

Let `N` be the number of slots, `k` the budget, `B = binom(N,k+1)`, and `S = B × max(k−2,0)`. The direct compiler emits one negative clause per size-`k+1` subset in lexicographic order. No clause appears when `k ≥ N`. Python admits direct enumeration when `B ≤ max(1,N²)`.

| Target | Variables | Clauses | Literal occurrences | Maximum width |
| --- | ---: | ---: | ---: | ---: |
| SAT | `N` | `B` | `(k+1)B` | `k+1` if `B>0`, otherwise 0 |
| 3-SAT | `N+S` | `B+3S` | `(k+1)B+6S` | `min(3,k+1)` if `B>0`, otherwise 0 |

Lean proves simultaneous minima for the SAT budget formula among CNFs that use the same original slots and express the budget on every assignment. For each minimal rejected mask, a rejecting row must contain the negative literal for every selected slot. Dropping any one selected slot yields an accepted mask, so that literal is required. No row can reject two different minimal rejected masks. This forces at least `B` rows, `(k+1)B` literal occurrences, and width `k+1` for an active budget. The result covers repeated literals, mixed polarities, and tautologies in competing formulas. Lower bounds with helper variables or other witness coordinates remain separate. [Lower bounds](DeletionDirectOptimal.lean)

## Unary prefix counter

After each nonfinal slot, the counter retains bits for thresholds 0 through `min(k, prefix length)`. Threshold zero is true, and thresholds beyond the row are false. It updates threshold `j` by taking the OR of the previous threshold-`j` bit and the AND of the previous threshold-`j−1` bit with the current input. Before the update it forbids crossing the bound, and the final slot needs only that overflow check. Lean proves these invariants and uses the checked full Boolean gate clauses to obtain unique extensions. The shared gate model checks signed ordering, constant folding, exact-key reuse of earlier results, and preservation of assertions when a gate is appended. [Folded gate model](DeletionLogic.lean)

For an active positive budget, the Python emitter's AND count is `A = Σ_{j=1}^{N−2} min(k−1,j)`, the OR count is `O = Σ_{j=1}^{N−2} min(k,j)`, and the number of overflow rows is `G = N−k`. The size vector is `(N+1+A+O, 1+3(A+O)+G, 1+7(A+O)+2G, W)`, where `W=3` if a gate was emitted and `W=2` otherwise. Both targets use this same budget tape. The replay checks these closed counts against actual emitted gates and clauses. A general Lean derivation of the closed AND and OR counts remains open.

To append positive graph rows of widths `b_i`, add their number to the clause count and `Σ_i b_i` to literal occurrences. For 3-SAT, let `T = Σ_i max(b_i−3,0)` for just these appended rows. Add `T` variables, another `3T` clauses, and another `6T` literal occurrences. Take the maximum of the budget width and the appended row width, capped at three in the 3-SAT target.

## Replay and scope

Run `python -m np.research.graph_deletion.verify_budget_cnf` after building the pinned `np/formal` project. The audit compares complete signed clause tapes and the actual witness extensions for both SAT targets. It exhausts all source masks through eight slots and independently enumerates all assignments for the smaller target formulas. The registered-path fixtures cover four deletion domains and include both slack cover views and positive cycle rows. Their complete raw deletion masks are checked with an independent residual graph oracle. [Audit](../../results/graph-deletion-budget-lean.json)

The recorded run checks 109 Lean declarations and 240 profiles, with 11,416 exact round trips, 172 complete target censuses, and six raw graph fixtures. Peak job memory was 966 MB. All 11 Python graph-deletion encoding tests passed.

The proofs compose with a supplied positive graph row tape. The binary budget and directed reachability encoders have separate proofs. Completeness of the production cycle enumerator, the undirected reachability encoders, and the automatic selector remain open. [Binary budgets](BINARY_BUDGET_CNF.md) · [Directed reachability](DIRECTED_REACH_CNF.md)
