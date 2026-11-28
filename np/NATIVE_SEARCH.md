# Native search and counted interfaces

These deterministic kernels improve the family grid without recovering or trusting the source instance of a reduction. They operate on the supplied target instance, retain its original witness convention and use general search when their checked conditions do not apply. These are tested baselines; no competitive performance or algorithmic novelty is claimed.

## MaxCut

Degree-two paths are compressed into exact two-boundary score/count tables. For a path of length d, the maximum score for fixed endpoints is d if their parity permits every edge to cross, and d-1 otherwise. The latter maximum has d completions, one choice for the missed edge. Parallel path contributions add scores and multiply counts.

Necessary parity conditions can be forced when violating a path-pair optimum loses more score than the threshold permits. Remaining boundaries use Boolean bucket elimination: multiply factors by adding scores and multiplying counts; eliminate a bit by maximizing score and adding counts on ties. Backtracking records preserve all optimal assignments, and expanding paths recovers original vertex bits. This is an instance of established elimination methods; see [Dechter, P81](PAPERS.md).

The specialized counter is used only if the computed maximum equals the requested threshold, or proves it unattainable. A threshold below the maximum can admit nonoptimal cuts, so it uses the complete native fallback. Excessive boundary width also triggers fallback. The first vertex remains false under the documented unordered-cut convention.

[Tests](tests/test_cut_elimination.py) compare full witness sets and counts on every graph through five vertices and thresholds from -1 through one above the edge count. They also check fixed variables, ties, the width cap, unused bits and signed-wire constructions.

## Steiner trees

A checked bipartite incidence network can expose an exact-cover interface: terminal elements plus a root, one nonterminal per indexed set, root edge cost equal to that set's cardinality, element edge cost u+1, and budget u(u+2). The predicate checks the graph, weights and budget directly. Reusing exact-cover search then preserves complete edge-set witnesses, including optional zero-cost leaves. Relabeling is supported; a failed predicate uses general acyclic edge search. [Argument](BOOLEAN_FAMILY.md), [tests](tests/test_steiner_transfer.py).

## Indexed arithmetic

Subset sum, partition and knapsack branch in descending item magnitude while mapping bits back to original positions. Remaining sum and GCD bounds prune impossible equalities; remaining profit bounds prune knapsack. Zero items and unconstrained remaining items contribute exact powers of two to counting. Equal weights/profits and equal capacity/goal form an equality case, with the same indexed witnesses. No numeric-value bound is confused with bit-length complexity.

[Tests](tests/test_numeric_search.py) cover all two-item weight/profit vectors over 0,1,2 and their threshold boundaries, as well as zero items, index order and large radix instances. Existing [numeric tests](tests/test_k25.py) exhaust subset sums and partitions through four items and include seeded general knapsacks.

## Coloring

Native DSATUR search remains the general fallback. Empty graphs have k^n labeled colorings; precolored vertices remove their independent choices. Normalized colorings of an empty graph count partitions into at most k blocks, computed using Stirling numbers. Complete graphs use falling factorials, or one normalized coloring when k is sufficient. These formulas avoid looping over huge binary-encoded palettes. [Tests](tests/test_coloring_count.py) compare all graphs through four vertices, small palettes and precolors against independent assignment oracles, with additional 128-bit palette boundaries.

## Reusable case library

The [JSON fixtures](fixtures/) store typed instances, explicit expected counts and roles for positive, negative and nontrivial cases. Separate invalid-encoding fixtures check rejection. [The fixture loader](testing/fixtures.py) uses an explicit type whitelist. Each registered primitive names a positive fixture; each genuinely nonbijective algorithm also names a strict increase and an exact comparison on the same source. If the comparator changes to a normalized target relation, that change is explicitly recorded.

The portable fixtures complement exhaustive generators; they are not a claim to exhaust every boundary for every inventoried problem. The family-grid evidence checks positive and negative end-to-end instances, while family-specific tests cover their stated larger finite scopes. Lean formalization remains a separate obligation.

## Graph deletion and bounded counts

The [deletion family](GRAPH_DELETION.md) uses independent cycle/odd-cycle detection and disjoint first-deleted-slot branches. Once the residual predicate holds, all remaining optional deletions are counted under the budget. SCC/component cardinality polynomials, free-slot binomial factors and checked cover-pattern kernels preserve redundant deletions and unequal auxiliary fibers. The graph-only table recognizer can eliminate uniquely determined local rows in reverse SAT encodings. See the native and encoding test suites and the hashed family report; these deterministic baselines have no competitive-performance certificate.

## Clique partitions and variable-length walks

[Canonical clique partitions](CLIQUE_PARTITIONS.md) count all bounded unordered blocks. Component/Stirling polynomials and simplicial conflict elimination also accelerate the existing normalized coloring counter. The binary SAT compiler transfers functional value precedence with a shared prefix maximum; raw labeled-color counts remain separate. [Long paths/cycles](LONG_WALKS.md) reuse the mature Hamiltonian kernels at spanning bounds and use component formulas or endpoint/visited-set counts at other bounds. A unique sentinel suffix prevents padding multiplicities.
