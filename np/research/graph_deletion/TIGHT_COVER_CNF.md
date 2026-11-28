# Tight-cover deletion to SAT and 3-SAT

The plain tight-cover branch of `deletion_to_cnf` retains only the base cover bits. After the constant cases, it applies when a checked graph view has a clique partition whose lower bound equals the deletion budget and the functional-row shortcut does not apply. The Lean reduction composes the raw fan, directed port, and bidirected witness maps with a shared CNF emitter. It proves both inverses on ordinary deletion masks and assignments. The decoder restores every mask bit outside the core to false. The width-three path also gives each satisfying assignment exactly one extension to its new variables. [Raw adapters](DeletionTightCNF.lean) · [Emitter and parameters](TightCoverCNF.lean)

Write `N` for the number of core vertices, `M` for the number of base edges, and `q` for the number of blocks. Let `b_i` count the vertices in block `i` and let `S = Σ_i max(b_i − 3, 0)`. The compiler emits one negative row per block in partition order, then one positive pair per base edge in edge order. Let `K` be the maximum of all block sizes and the value 2 if there is any edge, with the empty maximum equal to zero.

| Target | Declared variables | Clauses | Literal occurrences | Maximum width |
| --- | ---: | ---: | ---: | ---: |
| SAT | `N` | `M + q` | `2M + N` | `K` |
| 3-SAT | `N + S` | `M + q + 3S` | `2M + N + 6S` | `min(3, K)` |

A cover omits at most one vertex per clique. Each negative row requires at least one omitted vertex in its clique, so satisfying words have exactly `N − q` deleted core vertices. If the output is satisfiable, each negative block row is indispensable when the other emitted rows and variables are fixed. Starting from a satisfying word and deleting the last retained vertex in the specified block still satisfies every positive edge row and the other negative rows. This proves an irredundancy result for deleting rows from the flat emitter. Minima over alternative encodings, including decision and strict-division encodings, remain open in this branch.

## Replay

Run `python -m np.research.graph_deletion.verify_tight_cnf` from the repository root after building the pinned `np/formal` project. The audit checks 27 Lean declarations and replays 11 profiles with 94 round trips. It compares the complete signed clause tapes, both witness counts, and the unique prefix extensions with the registered Python constructor. It enumerates raw deletion masks with an independent residual-graph oracle and SAT assignments with a separate truth evaluator. Cases include the empty true output, a tight instance with zero masks, a protected one-satellite fan, path-only and asymmetric arc bundles, and multiple cliques that allocate fresh prefix variables. [Reproducible audit](../../results/graph-deletion-tight-cnf-lean.json)

The certificate tests cover the accepted parser branch for a supplied clique partition. The functional-table shortcut and all three fallback budget encodings have separate Lean proofs. Arbitrary-input correspondence with Python clique discovery and the fallback graph encodings are separate proof obligations. [Raw graph views](RAW_GRAPH_VIEWS.md) · [Functional tables](FUNCTIONAL_TABLE_CNF.md) · [Direct and unary budgets](DELETION_BUDGET_CNF.md) · [Binary budgets](BINARY_BUDGET_CNF.md)
