# Binary deletion budgets

The binary encoder starts with one word per deletion bit. At each level it adds adjacent words and carries an unpaired word to the next level. Each merge uses a little-endian ripple adder. Lean checks the gate order, range at every merge, and omission of the final carry. Padding with zero keeps the represented values unchanged. The final word represents the exact number of selected slots on every input. [Ripple adder](DeletionBinaryAdder.lean) · [Balanced tree](DeletionBinaryTree.lean)

With `N>0` slots the final word has `W = bit_length(N)` bits. Lean proves this width is minimal among unsigned registers representing every input count, since the all-selected assignment attains `N`. It also proves that the comparison accepts exactly for counts at most `k`. The gate definitions and the width-three prefix compiler give unique extensions for SAT and 3-SAT. Positive graph rows can be appended to the same witness map. [Budget witnesses](DeletionBinaryBudget.lean) · [Clause normalization](DeletionClauseLogic.lean)

## Size formulas

At a merge of subtrees with `a` and `b` leaves, let `u ≤ v` be their word widths and `d = bit_length(a+b)`. Summing the following contributions over the adjacent-pair merges gives counts `A,O,X` for the three gate types.

| Gate | Contribution per merge |
| --- | --- |
| AND | `u + min(v,d−1) − 1` |
| OR | `u − 1` |
| XOR | `u + v − 1` |

For each zero digit `j` of the `W`-bit bound, the comparator emits one clause of width `r_j = 1 + popcount(k >> (j+1))`. Let `R` count these clauses and let `H = Σ_j r_j`. For the width-three variant, let `S = Σ_j max(r_j−3,0)`. Let `K` be the maximum of the comparator widths and the gate width, where the gate width is three when there is a merge and one for the constant-only case.

| Target | Variables | Clauses | Literal occurrences | Maximum width |
| --- | ---: | ---: | ---: | ---: |
| SAT | `N+1+A+O+X` | `1+3(A+O)+4X+R` | `1+7(A+O)+12X+H` | `K` |
| 3-SAT | `N+1+A+O+X+S` | `1+3(A+O)+4X+R+3S` | `1+7(A+O)+12X+H+6S` | `min(3,K)` |

The executable Lean compiler supplies the actual widths and clause lists. The audit checks the gate-count and clause-count formulas against both implementations. An all-size Lean derivation of the gate-count recurrence remains open.

## Comparator optimality

Lean proves the unsigned comparison clause list simultaneously minimizes number of clauses, literal occurrences, and maximum width among CNFs on the original register bits that must handle every register value. The supports of the negative clauses form an antichain under containment. Each support gives a minimal rejected word. Satisfying the word obtained by clearing any one of its set bits forces a corresponding negative literal in any clause that rejects it. Thus different supports need different rejecting clauses, with at least their respective lengths. The same theorem applies to other CNFs defined by forbidden supports. Optimality of the combined counter and comparator, or comparison restricted to counts reachable from the tree, remains open. [Comparator theorem](DeletionComparatorOptimum.lean) · [Reusable lower bound](DeletionBlockerOptimum.lean)

## Replay and scope

Run `python -m np.research.graph_deletion.verify_binary_budget_cnf` after building the pinned `np/formal` project. The audit checks signed clause tapes, exact witness extensions, and independently enumerated small targets. It also checks greater widths around powers of two and tests complete raw witness sets for six graphs. Pure comparator profiles check each emitted minimal rejected word and all of its immediate predecessors. [Audit](../../results/graph-deletion-binary-budget-lean.json)

The recorded run checks 99 Lean declarations, 194 circuit profiles through 100 slots, 4,684 witness round trips, and 18 complete target censuses. The 127 comparator profiles cover 321 minimal rejected words. Peak job memory was 973 MB. All 11 graph-deletion encoding tests passed.

This fallback proof takes the positive graph rows as input. The directed reachability compiler has a separate proof that composes with the binary budget. Production cycle enumeration, the undirected reachability encodings, and the automatic selector remain open. [Directed reachability](DIRECTED_REACH_CNF.md)
