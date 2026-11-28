# Functional-table deletion to SAT and 3-SAT

At a checked tight clique bound, the reverse compiler keeps one Boolean per two-vertex block. It treats every other block as a table. For a row vertex, each edge to a pair vertex rules out that pair choice. The recognizer requires a shared input scope of at most three pairs for all rows in a table, distinct input patterns within each table, and no edges between different pair blocks or different table blocks. [Recognizer](DeletionTableParser.lean) · [Certificate checker](DeletionTableLayout.lean)

Lean proves that the source mask retains exactly one vertex per block. The forward map reads whether the second vertex of each pair was retained. The reverse map retains the specified vertex of each pair and the unique compatible vertex from each table. The raw adapters restore all remaining deletion bits to false. These maps are inverse on the complete sets of raw masks and satisfying assignments, so the counting factor is one for feedback vertex set, odd cycle transversal, directed feedback vertex set, and directed feedback arc set. [Witness maps](DeletionTableCodec.lean) · [Raw adapters](DeletionTightCNF.lean)

Let `P` be the number of two-vertex blocks, `a_i` the size of table `i`'s input scope, and `h_i` its number of rows. Write `d_i = 2^(a_i) − h_i`. The emitter lists the missing patterns in Boolean product order and emits one clause per pattern. A clause is false exactly at that pattern. Both SAT and 3-SAT receive the same signed clauses and no helper variables. [Emission and formulas](DeletionTableCNF.lean)

| Destination field | Exact value |
| --- | --- |
| Variables | `P` |
| Clauses | `Σ_i d_i` |
| Literal occurrences | `Σ_i a_i d_i` |
| Maximum clause width | `max({a_i : d_i > 0} ∪ {0})` |

When every table is complete, there are `2^P` raw masks. In this case the exact output `(P, 0, 0, 0)` simultaneously minimizes all four fields over CNFs with that model count. A decision reduction can return the zero-variable true formula. A strict uniform factor requires more than `P` declared variables. The factor-two control attains `(P+1, 0, 0, 0)` by appending a free bit, so strict division gives no instance-size saving in this class. The lower bound works without imposing any clause template on the competing output. [Complete-table minima and factor-two codec](DeletionTableOptimum.lean)

## Replay and scope

Run `python -m np.research.graph_deletion.verify_table_cnf` after building the pinned `np/formal` project. The audit runs Lean recognition on the supplied ordered partition and compares pair and table order, the full signed clause tape, both witness maps, and exact counts against Python. It uses an independent residual graph oracle for raw deletion masks. It also replays all factor-two words on complete tables and checks each tag fiber. Cases include no variables, a zero-input table, free pairs, a full binary table, contradictory constraints, and missing patterns of widths one through three. Separate rejection cases cover duplicate rows, cross-pair and cross-table edges, two neighbors from the same pair, different scopes within a table, and an oversized scope. [Reproducible audit](../../results/graph-deletion-table-cnf-lean.json)

The proof validates the shortcut given a checked tight partition and graph shape. Arbitrary-input refinement of Python clique discovery and size minima for incomplete tables remain open. The fallback compiler has separate direct, unary, and binary budget proofs. [Direct and unary budgets](DELETION_BUDGET_CNF.md) · [Binary budgets](BINARY_BUDGET_CNF.md)

The recorded run checks 92 Lean declarations, 25 recognition profiles, 16 complete raw mask sets, 47 exact round trips, and 46 factor-two round trips. Peak job memory was 962 MB.
