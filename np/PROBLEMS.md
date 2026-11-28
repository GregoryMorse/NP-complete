# Ranked catalog of problems and variants

Snapshot: 2026-10-28. This document contains **100 ranked research entries and 799 additional source entries**, plus tractable/counting controls. Several entries are intentionally related restrictions: a variant is a separate node when witnesses, encodings, or permitted reductions differ. Source entries can overlap; they are not a count of distinct verified NP-complete languages.

The maintained [full catalog.csv](catalog.csv) contains **899 rows**, matching all 100 ranked entries and the [799 additional entries farther down this document](#additional-established-source-entries). The separate [ranked_catalog.csv](ranked_catalog.csv) is the 100-row implementation queue. [inventory.csv](inventory.csv) retains the source-provenance view; these are current views with different purposes, not abandoned legacy files.

[All 899 parsimony statuses and the retained first-25 matrix](PARSIMONY.md) are explicit; [formal results](formal/README.md) have separate evidence. The [census ledger](CENSUS.md) covers six collections. Rank v1 remains stable. The selected family set has 50 executable relations, including ranks 49, 51 and 52. The executable contiguous prefix is K=47, with raw count recovery and explicit normalized-exact views; ordinary raw parsimony has prefix K=12. [Current verification](STATUS.md), [set/matching constructions](SET_MATCHING.md), [graph-deletion constructions](GRAPH_DELETION.md), [exact formulas](REDUCTION_FORMULAS.md) and [parameter profiles](PARAMETERS.md). Raw coloring and NAE relations retain their own counting conventions and obstructions.

## Meaning of the ranking

This is an editorial implementation priority, **not a measured scientific ranking**. Order reflects practical use, centrality in reductions, solver ideas transferable to other domains, available benchmarks, and continuity with `sat.py`. SAT and 3-SAT lead; Hamiltonian problems follow because they are the user's central research interest. Changing the order must create a new ranking version rather than silently changing existing matrix indices.

Evidence keys: **K** = a member/explicit modern interpretation of Karp's original list; **S** = Boolean constraint family covered by Schaefer; **T** = textbook family; **C** = optimization-compendium family; **B** = benchmark-library family; **Q** = candidate whose exact variant requires a proof-source audit. A family-level source is a discovery pointer, not a proof audit of every restriction. Executable representations cover ranks 1-47, including explicit direction-tagged graph-map conventions. [Every ranked entry has parameter requirements](PARAMETERS.md#every-ranked-entry); later schemas and unverified aliases retain pending states.

Source entry points: [Karp's paper](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf), [Schaefer's paper](https://doi.org/10.1145/800133.804350), [Erickson's textbook](https://jeffe.cs.illinois.edu/teaching/algorithms/), [Crescenzi–Kann compendium](https://www.csc.kth.se/tcs/compendium/), [CSPLib](https://www.csplib.org/Problems/), [OR-Library](https://people.brunel.ac.uk/~mastjjb/jeb/info.html). The compendium is historical and explicitly says its results were last updated in 2000; do not use it to certify a current best bound.

Unless stated otherwise, graphs are finite, simple, and labeled; integer data are binary encoded; thresholds are part of the input. “Count” means count accepting witnesses under the specified convention, not count optimal solutions. Each table definition is a concise working specification. `Q` entries are excluded from future squares until their variant and complexity classification have been audited.

## Ranking v1

| Rank | Stable ID | Decision question / witnesses | Evidence; key issue |
|---:|---|---|---|
| 1 | `sat` | Does a CNF have a satisfying full Boolean assignment? | K; retain declared unused variables for counting. |
| 2 | `3sat` | SAT with clause width at most three. | K; empty/unit/binary clauses allowed. |
| 3 | `directed-hamiltonian-cycle` | Is there a directed cycle visiting every vertex once? | K; cycles modulo rotation, orientation retained. |
| 4 | `undirected-hamiltonian-cycle` | Is there a simple spanning cycle? | K; edge sets, modulo rotation and reversal, n≥3. |
| 5 | `tsp` | Is there a tour of total integer weight at most B? | T; undirected tours modulo reversal. |
| 6 | `binary-ilp` | Does Ax≤b have a solution x∈{0,1}ⁿ? | K; count vectors, not simplex bases. |
| 7 | `vertex-cover` | Is there a vertex cover C with size(C)≤k? | K; count all qualifying subsets. |
| 8 | `independent-set` | Is there an independent set S with size(S)≥k? | T; distinguish exactly-k counting. |
| 9 | `clique` | Is there a clique S with size(S)≥k? | K; distinguish maximal, maximum, and exactly-k. |
| 10 | `exact-cover` | Can an indexed subfamily cover each universe element exactly once? | K; duplicate/empty sets retain IDs. |
| 11 | `set-cover` | Do at most k indexed sets cover the universe? | K; families are indexed. |
| 12 | `hitting-set` | Is there a subset of at most k elements meeting every set? | K family; historical terminology differs. |
| 13 | `graph-coloring` | Is there a proper coloring into labeled colors 1..k? | K; raw labeled counts have symmetry. |
| 14 | `3-coloring` | Is there a proper labeled three-coloring? | T; separate anchored/orbit variants. |
| 15 | `subset-sum` | Does a subset of indexed nonnegative integers sum to T? | K's knapsack formulation; count indices. |
| 16 | `knapsack` | Is weight≤W and profit≥P possible with 0/1 item choices? | T; not identical to Karp's naming. |
| 17 | `partition` | Can indexed positive integers be split into equal sums? | K; count unordered complementary pairs. |
| 18 | `max-cut` | Does an undirected graph have a cut with at least k crossing edges? | K; count unordered sides, or anchor a vertex. |
| 19 | `maxsat` | Can at least k CNF clauses be satisfied? | C; count full assignments above threshold. |
| 20 | `weighted-partial-maxsat` | Can all hard clauses and soft cost≤B be achieved? | C; distinguish feasible from optimal models. |
| 21 | `directed-hamiltonian-path` | Is there an ordered spanning directed path? | T; endpoints free; one empty path. Native/RB01 implemented. |
| 22 | `undirected-hamiltonian-path` | Is there a spanning path, modulo reversal? | T; one empty/singleton path. Native/RB01 implemented. |
| 23 | `st-directed-hamiltonian-path` | Is there a spanning path from specified s to t? | T; endpoints part of input. |
| 24 | `steiner-tree` | Is there an edge-set tree connecting all terminals with weight≤B? | K; do not count arbitrary connected supersets. |
| 25 | `dominating-set` | Can at most k vertices dominate all vertices? | T; closed-neighborhood convention. |
| 26 | `set-packing` | Are at least k indexed sets pairwise disjoint? | K; equal and empty rows retained. Native conflict kernel and exact incidence bridges. [Conventions](SET_MATCHING.md). |
| 27 | `x3c` | Is there an exact cover by distinct 3-element sets? | T; universe size divisible by three; row-subset witnesses. [Conventions](SET_MATCHING.md). |
| 28 | `3-dimensional-matching` | Does a distinct triple family T?X?Y?Z contain at least k disjoint triples? | K family; rectangular parts allowed; full membership vectors. [Conventions](SET_MATCHING.md). |
| 29 | `perfect-3-dimensional-matching` | Can distinct triples cover three equally sized parts exactly once? | T; raw set witnesses; signed exact-one bijection implemented. [Conventions](SET_MATCHING.md). |
| 30 | `positive-1-in-3sat` | Is exactly one variable true in each positive triple? | S; literal-free negation restriction explicit. |
| 31 | `1-in-3sat` | Is exactly one signed literal true in each triple? | S; occurrence/repetition convention required. |
| 32 | `nae-3sat` | Can each signed triple contain both truth values? | S; global complementation changes counts. |
| 33 | `positive-nae-3sat` | Can each 3-element hyperedge be nonmonochromatic? | S; hypergraph 2-coloring variant. |
| 34 | `circuit-sat` | Can the designated output of a Boolean DAG be true? | T; count input assignments only. |
| 35 | `pseudo-boolean-sat` | Do Boolean variables satisfy a set of integer linear constraints? | C; inequalities/equalities explicit. |
| 36 | `qubo-threshold` | Is xᵀQx+cᵀx≤B possible for Boolean x? | C; sparse coefficient and bit-size metrics. |
| 37 | `finite-csp` | Can finite-domain variables satisfy explicit finite constraints? | S/B; restrict representation and domain encoding. |
| 38 | `binary-csp` | Can finite-domain variables satisfy unary/binary table constraints? | T/B; domain size part of input. |
| 39 | `list-3-coloring` | Can each vertex choose a proper color from its list⊆{1,2,3}? | C; list labels remove some symmetries. |
| 40 | `precoloring-extension-3` | Can a partial labeled three-color assignment be extended? | C; executable totalization treats conflicting fixed colors as NO. [Conventions](GRAPH_MAPS.md). |
| 41 | `graph-homomorphism` | Is there an edge-preserving map G→H, both input graphs? | C; common explicit direction flag; full maps. Exact incoming emits DAGs; undirected-only restriction separate. [Conventions](GRAPH_MAPS.md). |
| 42 | `subgraph-isomorphism` | Is there an injective adjacency-preserving map G→H? | C; direction-tagged graphs; count full embeddings, not image sets. [Conventions](GRAPH_MAPS.md). |
| 43 | `induced-subgraph-isomorphism` | Is an injective G→H map preserving edges and nonedges possible? | C; direction-tagged graphs; full embeddings retain automorphisms. [Conventions](GRAPH_MAPS.md). |
| 44 | `feedback-vertex-set` | Can at most k vertices be removed to make an undirected graph acyclic? | T; forest residual; all vertex-deletion subsets of size <= signed k. [Executable](GRAPH_DELETION.md). |
| 45 | `directed-feedback-vertex-set` | Can at most k vertices be removed to make a digraph acyclic? | K; DAG residual; all vertex-deletion subsets of size <= signed k. [Executable](GRAPH_DELETION.md). |
| 46 | `directed-feedback-arc-set` | Can at most k arcs be removed to make a digraph acyclic? | K; full canonical arc-membership vectors of size <= signed k; undirected feedback-edge set is in P. [Executable](GRAPH_DELETION.md). |
| 47 | `odd-cycle-transversal` | Can at most k vertices be removed to leave a bipartite graph? | C; bipartite residual; all vertex-deletion subsets of size <= signed k. [Executable](GRAPH_DELETION.md). |
| 48 | `edge-clique-cover` | Can at most k cliques cover every edge? | C; define family order/repetitions before counting. |
| 49 | `vertex-clique-partition` | Can vertices be partitioned into at most k cliques? | Karp GT15; all unordered nonempty clique blocks <= signed k, with restricted-growth labels. [Executable](CLIQUE_PARTITIONS.md). |
| 50 | `biclique` | Is there a complete bipartite subgraph with sides of size at least k each? | C; sides and orientations need conventions. |
| 51 | `longest-path` | Is there a simple path with at least k vertices? | T; nonempty undirected vertex tuples, length >= signed k, quotient reversal; weighted/directed variants separate. [Executable](LONG_WALKS.md). |
| 52 | `longest-cycle` | Is there a simple cycle with at least k vertices? | T; simple undirected cycles, at least max(3,k) vertices; quotient rotation/reversal. [Executable](LONG_WALKS.md). |
| 53 | `metric-tsp` | Does a complete integer metric admit a tour of length≤B? | T; triangle inequality promise. |
| 54 | `asymmetric-tsp` | Is there a directed tour of length≤B? | C; do not identify reversed tours. |
| 55 | `capacitated-vehicle-routing` | Can depot tours serve all demands within capacity and total cost≤B? | B/Q; number of vehicles and route identities fixed in spec. |
| 56 | `edge-disjoint-paths` | Can input terminal pairs be joined by mutually edge-disjoint paths? | C; number of pairs is variable. |
| 57 | `vertex-disjoint-paths` | Can input terminal pairs be joined with mutually disjoint internal vertices? | C; terminal coincidences must be specified. |
| 58 | `multiway-cut` | Can edges of total cost≤B separate all designated terminals? | C; ≥3 terminals, undirected. |
| 59 | `multicut` | Can edges of total cost≤B separate every specified terminal pair? | C; cut sets, not partitions. |
| 60 | `minimum-bisection` | Can an even-order graph be split equally with at most k crossing edges? | C; identify complementary halves. |
| 61 | `balanced-separator` | Is there a vertex set of size≤k leaving components of size≤2n/3? | Q; balance/rounding convention needs proof audit. |
| 62 | `bandwidth` | Is there a vertex ordering with max edge span≤k? | C; reversal counted separately unless quotiented. |
| 63 | `cutwidth` | Is there an ordering with at most k crossing edges at every cut? | C; permutations are witnesses. |
| 64 | `treewidth` | Is there a tree decomposition of width≤k? | C; use bounded canonical certificate for counting. |
| 65 | `pathwidth` | Is there a path decomposition of width≤k? | C; arbitrary decompositions have redundant encodings. |
| 66 | `minimum-fill-in` | Can at most k edges be added to obtain a chordal graph? | C; count fill edge sets. |
| 67 | `cluster-editing` | Can at most k edge additions/deletions produce disjoint cliques? | C; count edit sets, not edit orders. |
| 68 | `3-partition` | Can 3m numbers be partitioned into m triples each summing to B? | T; B/4<aᵢ<B/2, unordered triples. |
| 69 | `bin-packing` | Can positive integer items fit into at most k bins of capacity B? | C/B; bins unlabeled unless stated. |
| 70 | `2d-rectangle-packing` | Can integer-sided rectangles be placed without rotation in an integer bin? | B/Q; use bounded integer coordinate witnesses; audit restriction. |
| 71 | `multidimensional-knapsack` | Can a subset meet profit target and every capacity bound? | C/B; dimension part of input. |
| 72 | `generalized-assignment` | Can jobs be assigned to machines within capacities and cost≤B? | C/B; each job assigned once. |
| 73 | `uncapacitated-facility-location` | Can open facilities and client assignments achieve cost≤B? | C/B; assignments included in witnesses. |
| 74 | `p-median` | Can p facilities and assignments achieve total distance≤B? | C/B; count assignments versus facility subsets separately. |
| 75 | `p-center` | Can p centers give every client distance≤B? | C; witness can be center subset alone. |
| 76 | `set-partitioning-cost` | Can an exact cover have selected-set cost≤B? | C/B; indexed sets. |
| 77 | `quadratic-assignment` | Does a facility-location permutation have quadratic cost≤B? | C/B; count permutations. |
| 78 | `two-machine-makespan` | Can jobs be assigned to two identical machines with makespan≤B? | T; machines labeled for raw counting. |
| 79 | `parallel-machine-makespan` | Can jobs meet makespan B on m identical machines? | C/B; m variable; label convention explicit. |
| 80 | `unrelated-machine-makespan` | Can machine-dependent processing times meet makespan B? | C/B; assignments plus canonical start times. |
| 81 | `job-shop-makespan` | Can routed machine operations finish by B? | C/B; integral bounded start times. |
| 82 | `flow-shop-makespan` | Can jobs sharing a machine order finish by B, with ≥3 machines? | C/B; permutation and general schedules separate. |
| 83 | `resource-constrained-project-scheduling` | Can precedence-constrained resource-using jobs finish by B? | C/B; integral starts. |
| 84 | `total-weighted-tardiness` | Is there a one-machine job order with weighted tardiness≤B? | C/B; no discretionary idle time in witness. |
| 85 | `weighted-on-time-jobs` | Can a scheduled subset achieve on-time weight≥W by deadlines? | K job-sequencing family; audit original variant. |
| 86 | `precedence-unit-time-scheduling` | Can unit jobs with precedences finish by B on m processors? | C/Q; m is input, verify exact restriction. |
| 87 | `timetabling` | Can events be assigned slots/rooms satisfying explicit conflicts and capacities? | B/Q; freeze one finite CSP schema. |
| 88 | `latin-square-completion` | Can a partial n×n Latin square be completed? | T/B; n variable. |
| 89 | `generalized-sudoku` | Can a partial b²×b² Sudoku be completed? | T/B; b variable; fixed 9×9 is finite. |
| 90 | `nonogram` | Can a variable-size grid realize given row/column run lengths? | Q; monochrome standard variant, proof audit pending. |
| 91 | `minesweeper-consistency` | Is a mine placement consistent with the given board clues? | Q; consistency differs from inference/probability. |
| 92 | `bounded-tiling` | Can an explicitly bounded rectangle be tiled using allowed tile types? | Q; dimensions unary/explicit area; binary exponential area excluded. |
| 93 | `shortest-common-supersequence` | Is there a string of length≤k containing every input string as a subsequence? | C; alphabet restrictions separate. |
| 94 | `shortest-common-superstring` | Is there a string of length≤k containing every input string contiguously? | C; count strings, not overlapping assembly orders. |
| 95 | `multiple-sequence-lcs` | Do variable-many input strings have a common subsequence of length≥k? | C; two-string LCS is in P. |
| 96 | `closest-string` | Is there a length-L string within Hamming radius d of every input string? | C; finite alphabet explicit. |
| 97 | `nearest-codeword` | Is some codeword of an input binary linear code within distance≤k of y? | Q; generator versus parity-check representation explicit. |
| 98 | `syndrome-decoding` | Is there an error vector e of weight≤k with He=s over GF(2)? | Q; vector witnesses, finite field fixed. |
| 99 | `bounded-petri-reachability` | Can a marking be reached within unary step budget T? | Q; not unrestricted Petri-net reachability. |
| 100 | `bounded-planning` | Is there a classical plan of at most unary T actions? | Q; explicit finite propositional action schema. |

Rows describe the familiar NP-complete variants or proposed precise restrictions of their families; `Q` deliberately withholds a variant-specific completeness assertion until its primary proof is checked. No row asserts that all conceivable versions of that problem are NP-complete. For example, counting arbitrary tree decompositions or schedules without a canonical bounded representation is not a well-defined finite witness-counting target.

## Karp's entire 21: terminology crosswalk

This is a historical membership crosswalk, not a claim that our modern witness conventions reproduce his counting semantics. Check the original statement before implementing a Karp gadget.

| Original name | Current ID / interpretation |
|---|---|
| Satisfiability | `sat` |
| 0-1 integer programming | `binary-ilp` |
| Clique | `clique` |
| Set packing | `set-packing` |
| Node cover | `vertex-cover` |
| Set covering | `set-cover` |
| Feedback node set | `directed-feedback-vertex-set` |
| Feedback arc set | `directed-feedback-arc-set` |
| Directed Hamilton circuit | `directed-hamiltonian-cycle` |
| Undirected Hamilton circuit | `undirected-hamiltonian-cycle` |
| Satisfiability with ≤3 literals per clause | `3sat` |
| Chromatic number | `graph-coloring` |
| Clique cover | `vertex-clique-partition`, not edge-clique cover |
| Exact cover | `exact-cover` |
| Hitting set | Original exact-intersection formulation: create `exact-hitting-set` before porting; do not silently use ordinary `hitting-set`. |
| Steiner tree | `steiner-tree`; audit weighted graph conventions |
| 3-dimensional matching | `3-dimensional-matching` / perfect threshold restriction |
| Knapsack | Historical equality formulation maps to `subset-sum` |
| Job sequencing | `weighted-on-time-jobs`; audit deadlines/penalties |
| Partition | `partition` |
| Max cut | `max-cut`; audit weights |

## Controls and adjacent counting problems

These are deliberately **outside** the NP-complete square. They can receive one-way encodings into SAT; reverse decision reductions would have major consequences.

| ID | Track and purpose |
|---|---|
| `2sat` | Decision in P via SCC; #2SAT is a different, hard counting task. |
| `horn-sat` | Decision in P via least fixed point; count all models separately. |
| `xor-sat` | Decision and counting via Gaussian elimination; n−rank free bits. |
| `dnf-sat` | Decision easy; exact #DNF is a separate counting problem. |
| `bipartite-matching` | Decision/optimization in P; count perfect matchings separately. |
| `perfect-matching` | Decision in P; distinguishes existence from counting hardness. |
| `permanent-01` | #P-complete counting function; not an NP decision language. |
| `linear-extensions` | Topological-order existence easy; counting orders is a separate research node. |
| `undirected-feedback-edge-set` | Polynomial control: remove nonforest edges; do not confuse with feedback vertices/arcs. |
| `minimum-cut` | Polynomial control distinct from Max-Cut, multicut, and bisection. |
| `graph-isomorphism` | In NP; not known NP-complete; never silently place in the NP-complete square. |
| `integer-factorization-decision` | Specify exact language first; not a generic NP-complete node. |

Valiant's [permanent paper](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/Valiant_permanent.pdf) and [enumeration paper](https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/enumerate.pdf) motivate the separate counting track. Their counting reductions must not be reclassified as parsimonious decision many-one reductions.

## Next catalog work

Add exact-k variants, anchored three-coloring, rooted/oriented cycles, exact hitting set, planar restrictions, degree bounds, bounded-occurrence SAT, and weighted/projected witness relations as explicit subnodes. Then add primary theorem locators and known algorithm/encoding bounds to every row. Keep parameterized, approximation, promise, randomized, and algebraic reductions in separate fields; none is interchangeable with the default deterministic decision many-one contract.

<!-- BEGIN BROAD INVENTORY -->
## Additional established source entries

The 100 ranked entries above and these 800 additional source records make up the 900-record inventory. Aliases and variant/classification audits remain explicit; these are not 900 distinct proved NP-complete languages. See [parameter profiles](PARAMETERS.md), [full provenance CSV](inventory.csv), and [census scope](CENSUS.md).

### Crescenzi-Kann

| ID | Problem or family | Locator | Evidence status |
|---|---|---|---|
| `ck:node10` | [MINIMUM VERTEX COVER](https://www.csc.kth.se/~viggo/wwwcompendium/node10.html) | node10.html | primary_catalog_entry_inspected |
| `ck:node11` | [MINIMUM DOMINATING SET](https://www.csc.kth.se/~viggo/wwwcompendium/node11.html) | node11.html | primary_catalog_entry_inspected |
| `ck:node12` | [MAXIMUM DOMATIC PARTITION](https://www.csc.kth.se/~viggo/wwwcompendium/node12.html) | node12.html | primary_catalog_entry_inspected |
| `ck:node13` | [MINIMUM EDGE DOMINATING SET](https://www.csc.kth.se/~viggo/wwwcompendium/node13.html) | node13.html | primary_catalog_entry_inspected |
| `ck:node14` | [MINIMUM INDEPENDENT DOMINATING SET](https://www.csc.kth.se/~viggo/wwwcompendium/node14.html) | node14.html | primary_catalog_entry_inspected |
| `ck:node15` | [MINIMUM GRAPH COLORING](https://www.csc.kth.se/~viggo/wwwcompendium/node15.html) | node15.html | primary_catalog_entry_inspected |
| `ck:node16` | [MINIMUM COLOR SUM](https://www.csc.kth.se/~viggo/wwwcompendium/node16.html) | node16.html | primary_catalog_entry_inspected |
| `ck:node17` | [MAXIMUM ACHROMATIC NUMBER](https://www.csc.kth.se/~viggo/wwwcompendium/node17.html) | node17.html | primary_catalog_entry_inspected |
| `ck:node18` | [MINIMUM EDGE COLORING](https://www.csc.kth.se/~viggo/wwwcompendium/node18.html) | node18.html | primary_catalog_entry_inspected |
| `ck:node19` | [MINIMUM FEEDBACK VERTEX SET](https://www.csc.kth.se/~viggo/wwwcompendium/node19.html) | node19.html | primary_catalog_entry_inspected |
| `ck:node20` | [MINIMUM FEEDBACK ARC SET](https://www.csc.kth.se/~viggo/wwwcompendium/node20.html) | node20.html | primary_catalog_entry_inspected |
| `ck:node21` | [MINIMUM MAXIMAL MATCHING](https://www.csc.kth.se/~viggo/wwwcompendium/node21.html) | node21.html | primary_catalog_entry_inspected |
| `ck:node22` | [MAXIMUM TRIANGLE PACKING](https://www.csc.kth.se/~viggo/wwwcompendium/node22.html) | node22.html | primary_catalog_entry_inspected |
| `ck:node23` | [MAXIMUM H-MATCHING](https://www.csc.kth.se/~viggo/wwwcompendium/node23.html) | node23.html | primary_catalog_entry_inspected |
| `ck:node24` | [MINIMUM BOTTLENECK PATH MATCHING](https://www.csc.kth.se/~viggo/wwwcompendium/node24.html) | node24.html | primary_catalog_entry_inspected |
| `ck:node25` | [MINIMUM CLIQUE PARTITION](https://www.csc.kth.se/~viggo/wwwcompendium/node25.html) | node25.html | primary_catalog_entry_inspected |
| `ck:node26` | [MINIMUM K-CAPACITATED TREE PARTITION](https://www.csc.kth.se/~viggo/wwwcompendium/node26.html) | node26.html | primary_catalog_entry_inspected |
| `ck:node27` | [MAXIMUM BALANCED CONNECTED PARTITION](https://www.csc.kth.se/~viggo/wwwcompendium/node27.html) | node27.html | primary_catalog_entry_inspected |
| `ck:node28` | [MINIMUM CLIQUE COVER](https://www.csc.kth.se/~viggo/wwwcompendium/node28.html) | node28.html | primary_catalog_entry_inspected |
| `ck:node29` | [MINIMUM COMPLETE BIPARTITE SUBGRAPH COVER](https://www.csc.kth.se/~viggo/wwwcompendium/node29.html) | node29.html | primary_catalog_entry_inspected |
| `ck:node30` | [MINIMUM VERTEX DISJOINT CYCLE COVER](https://www.csc.kth.se/~viggo/wwwcompendium/node30.html) | node30.html | primary_catalog_entry_inspected |
| `ck:node31` | [MINIMUM CUT COVER](https://www.csc.kth.se/~viggo/wwwcompendium/node31.html) | node31.html | primary_catalog_entry_inspected |
| `ck:node33` | [MAXIMUM CLIQUE](https://www.csc.kth.se/~viggo/wwwcompendium/node33.html) | node33.html | primary_catalog_entry_inspected |
| `ck:node34` | [MAXIMUM INDEPENDENT SET](https://www.csc.kth.se/~viggo/wwwcompendium/node34.html) | node34.html | primary_catalog_entry_inspected |
| `ck:node35` | [MAXIMUM INDEPENDENT SEQUENCE](https://www.csc.kth.se/~viggo/wwwcompendium/node35.html) | node35.html | primary_catalog_entry_inspected |
| `ck:node36` | [MAXIMUM INDUCED SUBGRAPH WITH PROPERTY P](https://www.csc.kth.se/~viggo/wwwcompendium/node36.html) | node36.html | primary_catalog_entry_inspected |
| `ck:node37` | [MINIMUM VERTEX DELETION TO OBTAIN SUBGRAPH WITH PROPERTY P](https://www.csc.kth.se/~viggo/wwwcompendium/node37.html) | node37.html | primary_catalog_entry_inspected |
| `ck:node38` | [MINIMUM EDGE DELETION TO OBTAIN SUBGRAPH WITH PROPERTY P](https://www.csc.kth.se/~viggo/wwwcompendium/node38.html) | node38.html | primary_catalog_entry_inspected |
| `ck:node39` | [MAXIMUM INDUCED CONNECTED SUBGRAPH WITH PROPERTY P](https://www.csc.kth.se/~viggo/wwwcompendium/node39.html) | node39.html | primary_catalog_entry_inspected |
| `ck:node40` | [MINIMUM VERTEX DELETION TO OBTAIN CONNECTED SUBGRAPH WITH PROPERTY P](https://www.csc.kth.se/~viggo/wwwcompendium/node40.html) | node40.html | primary_catalog_entry_inspected |
| `ck:node41` | [MAXIMUM DEGREE-BOUNDED CONNECTED SUBGRAPH](https://www.csc.kth.se/~viggo/wwwcompendium/node41.html) | node41.html | primary_catalog_entry_inspected |
| `ck:node42` | [MAXIMUM PLANAR SUBGRAPH](https://www.csc.kth.se/~viggo/wwwcompendium/node42.html) | node42.html | primary_catalog_entry_inspected |
| `ck:node43` | [MINIMUM EDGE DELETION K-PARTITION](https://www.csc.kth.se/~viggo/wwwcompendium/node43.html) | node43.html | primary_catalog_entry_inspected |
| `ck:node44` | [MAXIMUM K-COLORABLE SUBGRAPH](https://www.csc.kth.se/~viggo/wwwcompendium/node44.html) | node44.html | primary_catalog_entry_inspected |
| `ck:node45` | [MAXIMUM SUBFOREST](https://www.csc.kth.se/~viggo/wwwcompendium/node45.html) | node45.html | primary_catalog_entry_inspected |
| `ck:node46` | [MAXIMUM EDGE SUBGRAPH](https://www.csc.kth.se/~viggo/wwwcompendium/node46.html) | node46.html | primary_catalog_entry_inspected |
| `ck:node47` | [MINIMUM EDGE K-SPANNER](https://www.csc.kth.se/~viggo/wwwcompendium/node47.html) | node47.html | primary_catalog_entry_inspected |
| `ck:node48` | [MAXIMUM K-COLORABLE INDUCED SUBGRAPH](https://www.csc.kth.se/~viggo/wwwcompendium/node48.html) | node48.html | primary_catalog_entry_inspected |
| `ck:node49` | [MINIMUM EQUIVALENT DIGRAPH](https://www.csc.kth.se/~viggo/wwwcompendium/node49.html) | node49.html | primary_catalog_entry_inspected |
| `ck:node50` | [MINIMUM INTERVAL GRAPH COMPLETION](https://www.csc.kth.se/~viggo/wwwcompendium/node50.html) | node50.html | primary_catalog_entry_inspected |
| `ck:node51` | [MINIMUM CHORDAL GRAPH COMPLETION](https://www.csc.kth.se/~viggo/wwwcompendium/node51.html) | node51.html | primary_catalog_entry_inspected |
| `ck:node53` | [MINIMUM BANDWIDTH](https://www.csc.kth.se/~viggo/wwwcompendium/node53.html) | node53.html | primary_catalog_entry_inspected |
| `ck:node54` | [MINIMUM DIRECTED BANDWIDTH](https://www.csc.kth.se/~viggo/wwwcompendium/node54.html) | node54.html | primary_catalog_entry_inspected |
| `ck:node55` | [MINIMUM LINEAR ARRANGEMENT](https://www.csc.kth.se/~viggo/wwwcompendium/node55.html) | node55.html | primary_catalog_entry_inspected |
| `ck:node56` | [MINIMUM CUT LINEAR ARRANGEMENT](https://www.csc.kth.se/~viggo/wwwcompendium/node56.html) | node56.html | primary_catalog_entry_inspected |
| `ck:node58` | [MAXIMUM COMMON SUBGRAPH](https://www.csc.kth.se/~viggo/wwwcompendium/node58.html) | node58.html | primary_catalog_entry_inspected |
| `ck:node59` | [MAXIMUM COMMON INDUCED SUBGRAPH](https://www.csc.kth.se/~viggo/wwwcompendium/node59.html) | node59.html | primary_catalog_entry_inspected |
| `ck:node60` | [MAXIMUM COMMON EMBEDDED SUB-TREE](https://www.csc.kth.se/~viggo/wwwcompendium/node60.html) | node60.html | primary_catalog_entry_inspected |
| `ck:node61` | [MINIMUM GRAPH TRANSFORMATION](https://www.csc.kth.se/~viggo/wwwcompendium/node61.html) | node61.html | primary_catalog_entry_inspected |
| `ck:node63` | [LONGEST PATH WITH FORBIDDEN PAIRS](https://www.csc.kth.se/~viggo/wwwcompendium/node63.html) | node63.html | primary_catalog_entry_inspected |
| `ck:node64` | [SHORTEST PATH WITH FORBIDDEN PAIRS](https://www.csc.kth.se/~viggo/wwwcompendium/node64.html) | node64.html | primary_catalog_entry_inspected |
| `ck:node65` | [MINIMUM POINT-TO-POINT CONNECTION](https://www.csc.kth.se/~viggo/wwwcompendium/node65.html) | node65.html | primary_catalog_entry_inspected |
| `ck:node66` | [MINIMUM METRIC DIMENSION](https://www.csc.kth.se/~viggo/wwwcompendium/node66.html) | node66.html | primary_catalog_entry_inspected |
| `ck:node67` | [MINIMUM TREE WIDTH](https://www.csc.kth.se/~viggo/wwwcompendium/node67.html) | node67.html | primary_catalog_entry_inspected |
| `ck:node68` | [MINIMUM GRAPH INFERENCE](https://www.csc.kth.se/~viggo/wwwcompendium/node68.html) | node68.html | primary_catalog_entry_inspected |
| `ck:node71` | [MINIMUM K-SPANNING TREE](https://www.csc.kth.se/~viggo/wwwcompendium/node71.html) | node71.html | primary_catalog_entry_inspected |
| `ck:node72` | [MINIMUM DEGREE SPANNING TREE](https://www.csc.kth.se/~viggo/wwwcompendium/node72.html) | node72.html | primary_catalog_entry_inspected |
| `ck:node73` | [MINIMUM GEOMETRIC 3-DEGREE SPANNING TREE](https://www.csc.kth.se/~viggo/wwwcompendium/node73.html) | node73.html | primary_catalog_entry_inspected |
| `ck:node74` | [MAXIMUM LEAF SPANNING TREE](https://www.csc.kth.se/~viggo/wwwcompendium/node74.html) | node74.html | primary_catalog_entry_inspected |
| `ck:node75` | [MAXIMUM MINIMUM METRIC K-SPANNING TREE](https://www.csc.kth.se/~viggo/wwwcompendium/node75.html) | node75.html | primary_catalog_entry_inspected |
| `ck:node76` | [MINIMUM DIAMETER SPANNING SUBGRAPH](https://www.csc.kth.se/~viggo/wwwcompendium/node76.html) | node76.html | primary_catalog_entry_inspected |
| `ck:node77` | [MINIMUM COMMUNICATION COST SPANNING TREE](https://www.csc.kth.se/~viggo/wwwcompendium/node77.html) | node77.html | primary_catalog_entry_inspected |
| `ck:node78` | [MINIMUM STEINER TREE](https://www.csc.kth.se/~viggo/wwwcompendium/node78.html) | node78.html | primary_catalog_entry_inspected |
| `ck:node79` | [MINIMUM GEOMETRIC STEINER TREE](https://www.csc.kth.se/~viggo/wwwcompendium/node79.html) | node79.html | primary_catalog_entry_inspected |
| `ck:node80` | [MINIMUM GENERALIZED STEINER NETWORK](https://www.csc.kth.se/~viggo/wwwcompendium/node80.html) | node80.html | primary_catalog_entry_inspected |
| `ck:node81` | [MINIMUM ROUTING TREE CONGESTION](https://www.csc.kth.se/~viggo/wwwcompendium/node81.html) | node81.html | primary_catalog_entry_inspected |
| `ck:node82` | [MAXIMUM MINIMUM SPANNING TREE DELETING K EDGES](https://www.csc.kth.se/~viggo/wwwcompendium/node82.html) | node82.html | primary_catalog_entry_inspected |
| `ck:node83` | [MINIMUM UPGRADING SPANNING TREE](https://www.csc.kth.se/~viggo/wwwcompendium/node83.html) | node83.html | primary_catalog_entry_inspected |
| `ck:node85` | [MAXIMUM CUT](https://www.csc.kth.se/~viggo/wwwcompendium/node85.html) | node85.html | primary_catalog_entry_inspected |
| `ck:node86` | [MINIMUM CROSSING NUMBER](https://www.csc.kth.se/~viggo/wwwcompendium/node86.html) | node86.html | primary_catalog_entry_inspected |
| `ck:node87` | [MAXIMUM DIRECTED CUT](https://www.csc.kth.se/~viggo/wwwcompendium/node87.html) | node87.html | primary_catalog_entry_inspected |
| `ck:node88` | [MAXIMUM K-CUT](https://www.csc.kth.se/~viggo/wwwcompendium/node88.html) | node88.html | primary_catalog_entry_inspected |
| `ck:node89` | [MINIMUM NETWORK INHIBITION ON PLANAR GRAPHS](https://www.csc.kth.se/~viggo/wwwcompendium/node89.html) | node89.html | primary_catalog_entry_inspected |
| `ck:node90` | [MINIMUM K-CUT](https://www.csc.kth.se/~viggo/wwwcompendium/node90.html) | node90.html | primary_catalog_entry_inspected |
| `ck:node91` | [MINIMUM VERTEX K-CUT](https://www.csc.kth.se/~viggo/wwwcompendium/node91.html) | node91.html | primary_catalog_entry_inspected |
| `ck:node92` | [MINIMUM MULTIWAY CUT](https://www.csc.kth.se/~viggo/wwwcompendium/node92.html) | node92.html | primary_catalog_entry_inspected |
| `ck:node93` | [MINIMUM MULTI-CUT](https://www.csc.kth.se/~viggo/wwwcompendium/node93.html) | node93.html | primary_catalog_entry_inspected |
| `ck:node94` | [MINIMUM RATIO-CUT](https://www.csc.kth.se/~viggo/wwwcompendium/node94.html) | node94.html | primary_catalog_entry_inspected |
| `ck:node95` | [MINIMUM B-BALANCED CUT](https://www.csc.kth.se/~viggo/wwwcompendium/node95.html) | node95.html | primary_catalog_entry_inspected |
| `ck:node96` | [MINIMUM B-VERTEX SEPARATOR](https://www.csc.kth.se/~viggo/wwwcompendium/node96.html) | node96.html | primary_catalog_entry_inspected |
| `ck:node97` | [MINIMUM QUOTIENT CUT](https://www.csc.kth.se/~viggo/wwwcompendium/node97.html) | node97.html | primary_catalog_entry_inspected |
| `ck:node98` | [MINIMUM K-VERTEX CONNECTED SUBGRAPH](https://www.csc.kth.se/~viggo/wwwcompendium/node98.html) | node98.html | primary_catalog_entry_inspected |
| `ck:node99` | [MINIMUM K-EDGE CONNECTED SUBGRAPH](https://www.csc.kth.se/~viggo/wwwcompendium/node99.html) | node99.html | primary_catalog_entry_inspected |
| `ck:node100` | [MINIMUM BICONNECTIVITY AUGMENTATION](https://www.csc.kth.se/~viggo/wwwcompendium/node100.html) | node100.html | primary_catalog_entry_inspected |
| `ck:node101` | [MINIMUM STRONG CONNECTIVITY AUGMENTATION](https://www.csc.kth.se/~viggo/wwwcompendium/node101.html) | node101.html | primary_catalog_entry_inspected |
| `ck:node102` | [MINIMUM BOUNDED DIAMETER AUGMENTATION](https://www.csc.kth.se/~viggo/wwwcompendium/node102.html) | node102.html | primary_catalog_entry_inspected |
| `ck:node104` | [MINIMUM TRAVELING SALESPERSON](https://www.csc.kth.se/~viggo/wwwcompendium/node104.html) | node104.html | primary_catalog_entry_inspected |
| `ck:node105` | [MINIMUM METRIC TRAVELING SALESPERSON PROBLEM](https://www.csc.kth.se/~viggo/wwwcompendium/node105.html) | node105.html | primary_catalog_entry_inspected |
| `ck:node106` | [MINIMUM GEOMETRIC TRAVELING SALESPERSON](https://www.csc.kth.se/~viggo/wwwcompendium/node106.html) | node106.html | primary_catalog_entry_inspected |
| `ck:node107` | [MINIMUM METRIC TRAVELING K-SALESPERSON PROBLEM](https://www.csc.kth.se/~viggo/wwwcompendium/node107.html) | node107.html | primary_catalog_entry_inspected |
| `ck:node108` | [MINIMUM METRIC BOTTLENECK WANDERING SALESPERSON PROBLEM](https://www.csc.kth.se/~viggo/wwwcompendium/node108.html) | node108.html | primary_catalog_entry_inspected |
| `ck:node109` | [MINIMUM CHINESE POSTMAN FOR MIXED GRAPHS](https://www.csc.kth.se/~viggo/wwwcompendium/node109.html) | node109.html | primary_catalog_entry_inspected |
| `ck:node110` | [MINIMUM K-CHINESE POSTMAN PROBLEM](https://www.csc.kth.se/~viggo/wwwcompendium/node110.html) | node110.html | primary_catalog_entry_inspected |
| `ck:node111` | [MINIMUM STACKER CRANE PROBLEM](https://www.csc.kth.se/~viggo/wwwcompendium/node111.html) | node111.html | primary_catalog_entry_inspected |
| `ck:node112` | [MINIMUM K-STACKER CRANE PROBLEM](https://www.csc.kth.se/~viggo/wwwcompendium/node112.html) | node112.html | primary_catalog_entry_inspected |
| `ck:node113` | [MINIMUM GENERAL ROUTING](https://www.csc.kth.se/~viggo/wwwcompendium/node113.html) | node113.html | primary_catalog_entry_inspected |
| `ck:node114` | [LONGEST PATH](https://www.csc.kth.se/~viggo/wwwcompendium/node114.html) | node114.html | primary_catalog_entry_inspected |
| `ck:node115` | [SHORTEST WEIGHT-CONSTRAINED PATH](https://www.csc.kth.se/~viggo/wwwcompendium/node115.html) | node115.html | primary_catalog_entry_inspected |
| `ck:node116` | [MINIMUM RECTILINEAR GLOBAL ROUTING](https://www.csc.kth.se/~viggo/wwwcompendium/node116.html) | node116.html | primary_catalog_entry_inspected |
| `ck:node117` | [MINIMUM TRAVELING REPAIRMAN](https://www.csc.kth.se/~viggo/wwwcompendium/node117.html) | node117.html | primary_catalog_entry_inspected |
| `ck:node118` | [MAXIMUM QUADRATIC ASSIGNMENT](https://www.csc.kth.se/~viggo/wwwcompendium/node118.html) | node118.html | primary_catalog_entry_inspected |
| `ck:node120` | [MAXIMUM PRIORITY FLOW](https://www.csc.kth.se/~viggo/wwwcompendium/node120.html) | node120.html | primary_catalog_entry_inspected |
| `ck:node121` | [MAXIMUM INTEGRAL K-MULTICOMMODITY FLOW ON TREES](https://www.csc.kth.se/~viggo/wwwcompendium/node121.html) | node121.html | primary_catalog_entry_inspected |
| `ck:node122` | [MAXIMUM DISJOINT CONNECTING PATHS](https://www.csc.kth.se/~viggo/wwwcompendium/node122.html) | node122.html | primary_catalog_entry_inspected |
| `ck:node123` | [MINIMUM MAXIMUM DISJOINT CONNECTING PATHS](https://www.csc.kth.se/~viggo/wwwcompendium/node123.html) | node123.html | primary_catalog_entry_inspected |
| `ck:node124` | [MINIMUM SINGLE-SINK EDGE INSTALLATION](https://www.csc.kth.se/~viggo/wwwcompendium/node124.html) | node124.html | primary_catalog_entry_inspected |
| `ck:node125` | [MINIMUM UNSPLITTABLE FLOW](https://www.csc.kth.se/~viggo/wwwcompendium/node125.html) | node125.html | primary_catalog_entry_inspected |
| `ck:node127` | [MINIMUM BROADCAST TIME](https://www.csc.kth.se/~viggo/wwwcompendium/node127.html) | node127.html | primary_catalog_entry_inspected |
| `ck:node128` | [MINIMUM K-CENTER](https://www.csc.kth.se/~viggo/wwwcompendium/node128.html) | node128.html | primary_catalog_entry_inspected |
| `ck:node129` | [MINIMUM K-CLUSTERING](https://www.csc.kth.se/~viggo/wwwcompendium/node129.html) | node129.html | primary_catalog_entry_inspected |
| `ck:node130` | [MINIMUM K-CLUSTERING SUM](https://www.csc.kth.se/~viggo/wwwcompendium/node130.html) | node130.html | primary_catalog_entry_inspected |
| `ck:node131` | [MINIMUM K-SUPPLIER](https://www.csc.kth.se/~viggo/wwwcompendium/node131.html) | node131.html | primary_catalog_entry_inspected |
| `ck:node132` | [MINIMUM K-MEDIAN](https://www.csc.kth.se/~viggo/wwwcompendium/node132.html) | node132.html | primary_catalog_entry_inspected |
| `ck:node133` | [MINIMUM DIAMETERS DECOMPOSITION](https://www.csc.kth.se/~viggo/wwwcompendium/node133.html) | node133.html | primary_catalog_entry_inspected |
| `ck:node134` | [MAXIMUM K-FACILITY DISPERSION](https://www.csc.kth.se/~viggo/wwwcompendium/node134.html) | node134.html | primary_catalog_entry_inspected |
| `ck:node135` | [MINIMUM FACILITY LOCATION](https://www.csc.kth.se/~viggo/wwwcompendium/node135.html) | node135.html | primary_catalog_entry_inspected |
| `ck:node136` | [MAXIMUM K-FACILITY LOCATION](https://www.csc.kth.se/~viggo/wwwcompendium/node136.html) | node136.html | primary_catalog_entry_inspected |
| `ck:node137` | [MINIMUM K-SWITCHING NETWORK](https://www.csc.kth.se/~viggo/wwwcompendium/node137.html) | node137.html | primary_catalog_entry_inspected |
| `ck:node138` | [MINIMUM BEND NUMBER](https://www.csc.kth.se/~viggo/wwwcompendium/node138.html) | node138.html | primary_catalog_entry_inspected |
| `ck:node139` | [MINIMUM LENGTH TRIANGULATION](https://www.csc.kth.se/~viggo/wwwcompendium/node139.html) | node139.html | primary_catalog_entry_inspected |
| `ck:node140` | [MINIMUM SEPARATING SUBDIVISION](https://www.csc.kth.se/~viggo/wwwcompendium/node140.html) | node140.html | primary_catalog_entry_inspected |
| `ck:node143` | [MAXIMUM 3-DIMENSIONAL MATCHING](https://www.csc.kth.se/~viggo/wwwcompendium/node143.html) | node143.html | primary_catalog_entry_inspected |
| `ck:node144` | [MAXIMUM SET PACKING](https://www.csc.kth.se/~viggo/wwwcompendium/node144.html) | node144.html | primary_catalog_entry_inspected |
| `ck:node145` | [MAXIMUM SET SPLITTING](https://www.csc.kth.se/~viggo/wwwcompendium/node145.html) | node145.html | primary_catalog_entry_inspected |
| `ck:node146` | [MINIMUM SET COVER](https://www.csc.kth.se/~viggo/wwwcompendium/node146.html) | node146.html | primary_catalog_entry_inspected |
| `ck:node147` | [MINIMUM EXACT COVER](https://www.csc.kth.se/~viggo/wwwcompendium/node147.html) | node147.html | primary_catalog_entry_inspected |
| `ck:node148` | [MINIMUM TEST COLLECTION](https://www.csc.kth.se/~viggo/wwwcompendium/node148.html) | node148.html | primary_catalog_entry_inspected |
| `ck:node149` | [MINIMUM HITTING SET](https://www.csc.kth.se/~viggo/wwwcompendium/node149.html) | node149.html | primary_catalog_entry_inspected |
| `ck:node150` | [MINIMUM GEOMETRIC DISK COVER](https://www.csc.kth.se/~viggo/wwwcompendium/node150.html) | node150.html | primary_catalog_entry_inspected |
| `ck:node152` | [MAXIMUM CONSTRAINED PARTITION](https://www.csc.kth.se/~viggo/wwwcompendium/node152.html) | node152.html | primary_catalog_entry_inspected |
| `ck:node153` | [MINIMUM 3-DIMENSIONAL ASSIGNMENT](https://www.csc.kth.se/~viggo/wwwcompendium/node153.html) | node153.html | primary_catalog_entry_inspected |
| `ck:node154` | [MAXIMUM CAPACITY REPRESENTATIVES](https://www.csc.kth.se/~viggo/wwwcompendium/node154.html) | node154.html | primary_catalog_entry_inspected |
| `ck:node155` | [MINIMUM SUM OF SQUARES](https://www.csc.kth.se/~viggo/wwwcompendium/node155.html) | node155.html | primary_catalog_entry_inspected |
| `ck:node156` | [MINIMUM ARRAY PARTITION](https://www.csc.kth.se/~viggo/wwwcompendium/node156.html) | node156.html | primary_catalog_entry_inspected |
| `ck:node157` | [MINIMUM RECTANGLE TILING](https://www.csc.kth.se/~viggo/wwwcompendium/node157.html) | node157.html | primary_catalog_entry_inspected |
| `ck:node160` | [MINIMUM BIN PACKING](https://www.csc.kth.se/~viggo/wwwcompendium/node160.html) | node160.html | primary_catalog_entry_inspected |
| `ck:node161` | [MINIMUM HEIGHT TWO DIMENSIONAL PACKING](https://www.csc.kth.se/~viggo/wwwcompendium/node161.html) | node161.html | primary_catalog_entry_inspected |
| `ck:node162` | [MAXIMUM D-VECTOR COVERING](https://www.csc.kth.se/~viggo/wwwcompendium/node162.html) | node162.html | primary_catalog_entry_inspected |
| `ck:node163` | [MINIMUM DYNAMIC STORAGE ALLOCATION](https://www.csc.kth.se/~viggo/wwwcompendium/node163.html) | node163.html | primary_catalog_entry_inspected |
| `ck:node165` | [SHORTEST COMMON SUPERSEQUENCE](https://www.csc.kth.se/~viggo/wwwcompendium/node165.html) | node165.html | primary_catalog_entry_inspected |
| `ck:node166` | [SHORTEST COMMON SUPERSTRING](https://www.csc.kth.se/~viggo/wwwcompendium/node166.html) | node166.html | primary_catalog_entry_inspected |
| `ck:node167` | [LONGEST COMMON SUBSEQUENCE](https://www.csc.kth.se/~viggo/wwwcompendium/node167.html) | node167.html | primary_catalog_entry_inspected |
| `ck:node168` | [MAXIMUM COMMON SUBTREE](https://www.csc.kth.se/~viggo/wwwcompendium/node168.html) | node168.html | primary_catalog_entry_inspected |
| `ck:node169` | [MAXIMUM COMMON POINT SET](https://www.csc.kth.se/~viggo/wwwcompendium/node169.html) | node169.html | primary_catalog_entry_inspected |
| `ck:node170` | [MINIMUM RECTANGLE COVER](https://www.csc.kth.se/~viggo/wwwcompendium/node170.html) | node170.html | primary_catalog_entry_inspected |
| `ck:node172` | [MINIMUM TREE COMPACT PACKING](https://www.csc.kth.se/~viggo/wwwcompendium/node172.html) | node172.html | primary_catalog_entry_inspected |
| `ck:node175` | [MAXIMUM CONSTRAINED SEQUENCING TO MINIMIZE TARDY TASK WEIGHT](https://www.csc.kth.se/~viggo/wwwcompendium/node175.html) | node175.html | primary_catalog_entry_inspected |
| `ck:node176` | [MINIMUM STORAGE-TIME SEQUENCING](https://www.csc.kth.se/~viggo/wwwcompendium/node176.html) | node176.html | primary_catalog_entry_inspected |
| `ck:node177` | [MINIMUM PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS](https://www.csc.kth.se/~viggo/wwwcompendium/node177.html) | node177.html | primary_catalog_entry_inspected |
| `ck:node178` | [MINIMUM SEQUENCING WITH RELEASE TIMES](https://www.csc.kth.se/~viggo/wwwcompendium/node178.html) | node178.html | primary_catalog_entry_inspected |
| `ck:node179` | [MINIMUM TIME-COST TRADEOFF](https://www.csc.kth.se/~viggo/wwwcompendium/node179.html) | node179.html | primary_catalog_entry_inspected |
| `ck:node181` | [MINIMUM MULTIPROCESSOR SCHEDULING](https://www.csc.kth.se/~viggo/wwwcompendium/node181.html) | node181.html | primary_catalog_entry_inspected |
| `ck:node182` | [MINIMUM PRECEDENCE CONSTRAINED SCHEDULING](https://www.csc.kth.se/~viggo/wwwcompendium/node182.html) | node182.html | primary_catalog_entry_inspected |
| `ck:node183` | [MINIMUM RESOURCE CONSTRAINED SCHEDULING](https://www.csc.kth.se/~viggo/wwwcompendium/node183.html) | node183.html | primary_catalog_entry_inspected |
| `ck:node184` | [MINIMUM PREEMPTIVE SCHEDULING WITH SET-UP TIMES](https://www.csc.kth.se/~viggo/wwwcompendium/node184.html) | node184.html | primary_catalog_entry_inspected |
| `ck:node185` | [MINIMUM MULTIPROCESSOR SCHEDULING WITH SPEED FACTORS](https://www.csc.kth.se/~viggo/wwwcompendium/node185.html) | node185.html | primary_catalog_entry_inspected |
| `ck:node186` | [MINIMUM PARALLEL PROCESSOR TOTAL FLOW TIME](https://www.csc.kth.se/~viggo/wwwcompendium/node186.html) | node186.html | primary_catalog_entry_inspected |
| `ck:node187` | [MINIMUM WEIGHTED COMPLETION TIME SCHEDULING](https://www.csc.kth.se/~viggo/wwwcompendium/node187.html) | node187.html | primary_catalog_entry_inspected |
| `ck:node188` | [MINIMUM 3-DEDICATED PROCESSOR SCHEDULING](https://www.csc.kth.se/~viggo/wwwcompendium/node188.html) | node188.html | primary_catalog_entry_inspected |
| `ck:node190` | [MINIMUM OPEN-SHOP SCHEDULING](https://www.csc.kth.se/~viggo/wwwcompendium/node190.html) | node190.html | primary_catalog_entry_inspected |
| `ck:node191` | [MINIMUM FLOW-SHOP SCHEDULING](https://www.csc.kth.se/~viggo/wwwcompendium/node191.html) | node191.html | primary_catalog_entry_inspected |
| `ck:node192` | [MINIMUM TWO-PROCESSOR FLOW-SHOP SCHEDULING WITH BATCH SET-UP TIMES](https://www.csc.kth.se/~viggo/wwwcompendium/node192.html) | node192.html | primary_catalog_entry_inspected |
| `ck:node193` | [MINIMUM JOB SHOP SCHEDULING](https://www.csc.kth.se/~viggo/wwwcompendium/node193.html) | node193.html | primary_catalog_entry_inspected |
| `ck:node195` | [MINIMUM FILE TRANSFER SCHEDULING](https://www.csc.kth.se/~viggo/wwwcompendium/node195.html) | node195.html | primary_catalog_entry_inspected |
| `ck:node196` | [MINIMUM SCHEDULE LENGTH](https://www.csc.kth.se/~viggo/wwwcompendium/node196.html) | node196.html | primary_catalog_entry_inspected |
| `ck:node197` | [MINIMUM VEHICLE SCHEDULING ON TREE](https://www.csc.kth.se/~viggo/wwwcompendium/node197.html) | node197.html | primary_catalog_entry_inspected |
| `ck:node199` | [MINIMUM 0-1 PROGRAMMING](https://www.csc.kth.se/~viggo/wwwcompendium/node199.html) | node199.html | primary_catalog_entry_inspected |
| `ck:node200` | [MAXIMUM BOUNDED 0-1 PROGRAMMING](https://www.csc.kth.se/~viggo/wwwcompendium/node200.html) | node200.html | primary_catalog_entry_inspected |
| `ck:node201` | [MAXIMUM PACKING INTEGER PROGRAMMING](https://www.csc.kth.se/~viggo/wwwcompendium/node201.html) | node201.html | primary_catalog_entry_inspected |
| `ck:node202` | [MINIMUM COVERING INTEGER PROGRAMMING](https://www.csc.kth.se/~viggo/wwwcompendium/node202.html) | node202.html | primary_catalog_entry_inspected |
| `ck:node203` | [MAXIMUM QUADRATIC PROGRAMMING](https://www.csc.kth.se/~viggo/wwwcompendium/node203.html) | node203.html | primary_catalog_entry_inspected |
| `ck:node204` | [MINIMUM GENERALIZED 0-1 ASSIGNMENT](https://www.csc.kth.se/~viggo/wwwcompendium/node204.html) | node204.html | primary_catalog_entry_inspected |
| `ck:node205` | [MINIMUM QUADRATIC 0-1 ASSIGNMENT](https://www.csc.kth.se/~viggo/wwwcompendium/node205.html) | node205.html | primary_catalog_entry_inspected |
| `ck:node206` | [MINIMUM PLANAR RECORD PACKING](https://www.csc.kth.se/~viggo/wwwcompendium/node206.html) | node206.html | primary_catalog_entry_inspected |
| `ck:node207` | [MINIMUM RELEVANT VARIABLES IN LINEAR SYSTEM](https://www.csc.kth.se/~viggo/wwwcompendium/node207.html) | node207.html | primary_catalog_entry_inspected |
| `ck:node208` | [MAXIMUM SATISFYING LINEAR SUBSYSTEM](https://www.csc.kth.se/~viggo/wwwcompendium/node208.html) | node208.html | primary_catalog_entry_inspected |
| `ck:node209` | [MINIMUM UNSATISFYING LINEAR SUBSYSTEM](https://www.csc.kth.se/~viggo/wwwcompendium/node209.html) | node209.html | primary_catalog_entry_inspected |
| `ck:node210` | [MAXIMUM HYPERPLANE CONSISTENCY](https://www.csc.kth.se/~viggo/wwwcompendium/node210.html) | node210.html | primary_catalog_entry_inspected |
| `ck:node211` | [MAXIMUM KNAPSACK](https://www.csc.kth.se/~viggo/wwwcompendium/node211.html) | node211.html | primary_catalog_entry_inspected |
| `ck:node212` | [MAXIMUM INTEGER M-DIMENSIONAL KNAPSACK](https://www.csc.kth.se/~viggo/wwwcompendium/node212.html) | node212.html | primary_catalog_entry_inspected |
| `ck:node213` | [MAXIMUM INTEGER K-CHOICE KNAPSACK](https://www.csc.kth.se/~viggo/wwwcompendium/node213.html) | node213.html | primary_catalog_entry_inspected |
| `ck:node214` | [MAXIMUM CLASS-CONSTRAINED KNAPSACK](https://www.csc.kth.se/~viggo/wwwcompendium/node214.html) | node214.html | primary_catalog_entry_inspected |
| `ck:node215` | [NEAREST LATTICE VECTOR](https://www.csc.kth.se/~viggo/wwwcompendium/node215.html) | node215.html | primary_catalog_entry_inspected |
| `ck:node216` | [MINIMUM BLOCK-ANGULAR CONVEX PROGRAMMING](https://www.csc.kth.se/~viggo/wwwcompendium/node216.html) | node216.html | primary_catalog_entry_inspected |
| `ck:node219` | [MAXIMUM SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF[Q]](https://www.csc.kth.se/~viggo/wwwcompendium/node219.html) | node219.html | primary_catalog_entry_inspected |
| `ck:node221` | [MINIMUM GRAPH MOTION PLANNING](https://www.csc.kth.se/~viggo/wwwcompendium/node221.html) | node221.html | primary_catalog_entry_inspected |
| `ck:node222` | [MINIMUM TRAVEL ROBOT LOCALIZATION](https://www.csc.kth.se/~viggo/wwwcompendium/node222.html) | node222.html | primary_catalog_entry_inspected |
| `ck:node225` | [MAXIMUM SATISFIABILITY](https://www.csc.kth.se/~viggo/wwwcompendium/node225.html) | node225.html | primary_catalog_entry_inspected |
| `ck:node226` | [MAXIMUM K-SATISFIABILITY](https://www.csc.kth.se/~viggo/wwwcompendium/node226.html) | node226.html | primary_catalog_entry_inspected |
| `ck:node227` | [MINIMUM K-SATISFIABILITY](https://www.csc.kth.se/~viggo/wwwcompendium/node227.html) | node227.html | primary_catalog_entry_inspected |
| `ck:node228` | [MAXIMUM NOT-ALL-EQUAL 3-SATISFIABILITY](https://www.csc.kth.se/~viggo/wwwcompendium/node228.html) | node228.html | primary_catalog_entry_inspected |
| `ck:node229` | [MINIMUM 3DNF SATISFIABILITY](https://www.csc.kth.se/~viggo/wwwcompendium/node229.html) | node229.html | primary_catalog_entry_inspected |
| `ck:node230` | [MAXIMUM DISTINGUISHED ONES](https://www.csc.kth.se/~viggo/wwwcompendium/node230.html) | node230.html | primary_catalog_entry_inspected |
| `ck:node231` | [MINIMUM DISTINGUISHED ONES](https://www.csc.kth.se/~viggo/wwwcompendium/node231.html) | node231.html | primary_catalog_entry_inspected |
| `ck:node232` | [MAXIMUM WEIGHTED SATISFIABILITY WITH BOUND](https://www.csc.kth.se/~viggo/wwwcompendium/node232.html) | node232.html | primary_catalog_entry_inspected |
| `ck:node233` | [MAXIMUM NUMBER OF SATISFIABLE FORMULAS](https://www.csc.kth.se/~viggo/wwwcompendium/node233.html) | node233.html | primary_catalog_entry_inspected |
| `ck:node234` | [MINIMUM NUMBER OF SATISFIABLE FORMULAS](https://www.csc.kth.se/~viggo/wwwcompendium/node234.html) | node234.html | primary_catalog_entry_inspected |
| `ck:node235` | [MINIMUM EQUIVALENCE DELETION](https://www.csc.kth.se/~viggo/wwwcompendium/node235.html) | node235.html | primary_catalog_entry_inspected |
| `ck:node236` | [MAXIMUM K-CONSTRAINT SATISFACTION](https://www.csc.kth.se/~viggo/wwwcompendium/node236.html) | node236.html | primary_catalog_entry_inspected |
| `ck:node237` | [MINIMUM LENGTH EQUIVALENT FREGE PROOF](https://www.csc.kth.se/~viggo/wwwcompendium/node237.html) | node237.html | primary_catalog_entry_inspected |
| `ck:node239` | [MAXIMUM HORN CORE](https://www.csc.kth.se/~viggo/wwwcompendium/node239.html) | node239.html | primary_catalog_entry_inspected |
| `ck:node240` | [MAXIMUM RENAMABLE HORN SUBFORMULA](https://www.csc.kth.se/~viggo/wwwcompendium/node240.html) | node240.html | primary_catalog_entry_inspected |
| `ck:node243` | [MINIMUM CONSISTENT FINITE AUTOMATON](https://www.csc.kth.se/~viggo/wwwcompendium/node243.html) | node243.html | primary_catalog_entry_inspected |
| `ck:node244` | [LONGEST COMPUTATION](https://www.csc.kth.se/~viggo/wwwcompendium/node244.html) | node244.html | primary_catalog_entry_inspected |
| `ck:node245` | [SHORTEST COMPUTATION](https://www.csc.kth.se/~viggo/wwwcompendium/node245.html) | node245.html | primary_catalog_entry_inspected |
| `ck:node247` | [MINIMUM LOCALLY TESTABLE AUTOMATON ORDER](https://www.csc.kth.se/~viggo/wwwcompendium/node247.html) | node247.html | primary_catalog_entry_inspected |
| `ck:node249` | [MINIMUM PERMUTATION GROUP BASE](https://www.csc.kth.se/~viggo/wwwcompendium/node249.html) | node249.html | primary_catalog_entry_inspected |
| `ck:node252` | [MINIMUM REGISTER SUFFICIENCY](https://www.csc.kth.se/~viggo/wwwcompendium/node252.html) | node252.html | primary_catalog_entry_inspected |
| `ck:node253` | [MINIMUM LOCAL REGISTER ALLOCATION](https://www.csc.kth.se/~viggo/wwwcompendium/node253.html) | node253.html | primary_catalog_entry_inspected |
| `ck:node255` | [MAXIMUM BETWEENNESS](https://www.csc.kth.se/~viggo/wwwcompendium/node255.html) | node255.html | primary_catalog_entry_inspected |
| `ck:node256` | [MINIMUM DECISION TREE](https://www.csc.kth.se/~viggo/wwwcompendium/node256.html) | node256.html | primary_catalog_entry_inspected |
| `ck:node257` | [NEAREST CODEWORD](https://www.csc.kth.se/~viggo/wwwcompendium/node257.html) | node257.html | primary_catalog_entry_inspected |
| `ck:node258` | [NEAREST STRING](https://www.csc.kth.se/~viggo/wwwcompendium/node258.html) | node258.html | primary_catalog_entry_inspected |
| `ck:node259` | [MINIMUM TREE ALIGNMENT](https://www.csc.kth.se/~viggo/wwwcompendium/node259.html) | node259.html | primary_catalog_entry_inspected |
| `ck:node260` | [MAXIMUM STRING FOLDING](https://www.csc.kth.se/~viggo/wwwcompendium/node260.html) | node260.html | primary_catalog_entry_inspected |
| `ck:node261` | [MINIMUM ATTRACTION RADIUS FOR BINARY HOPFIELD NET](https://www.csc.kth.se/~viggo/wwwcompendium/node261.html) | node261.html | primary_catalog_entry_inspected |
| `ck:node262` | [MAXIMUM CHANNEL ASSIGNMENT](https://www.csc.kth.se/~viggo/wwwcompendium/node262.html) | node262.html | primary_catalog_entry_inspected |
| `ck:node263` | [MINIMUM K-LINK PATH IN A POLYGON](https://www.csc.kth.se/~viggo/wwwcompendium/node263.html) | node263.html | primary_catalog_entry_inspected |
| `ck:node264` | [MINIMUM SIZE ULTRAMETRIC TREE](https://www.csc.kth.se/~viggo/wwwcompendium/node264.html) | node264.html | primary_catalog_entry_inspected |
| `ck:node265` | [MINIMUM PARTITION OF RECTANGLE WITH INTERIOR POINTS](https://www.csc.kth.se/~viggo/wwwcompendium/node265.html) | node265.html | primary_catalog_entry_inspected |
| `ck:node266` | [MINIMUM SORTING BY REVERSALS](https://www.csc.kth.se/~viggo/wwwcompendium/node266.html) | node266.html | primary_catalog_entry_inspected |
| `ck:node267` | [MAXIMUM COMPATIBLE BINARY CONSTRAINT SATISFACTION](https://www.csc.kth.se/~viggo/wwwcompendium/node267.html) | node267.html | primary_catalog_entry_inspected |
| `ck:node268` | [SHORTEST PATH MOTION IN 3 DIMENSIONS](https://www.csc.kth.se/~viggo/wwwcompendium/node268.html) | node268.html | primary_catalog_entry_inspected |
| `ck:node269` | [MAXIMUM MAP LABELING](https://www.csc.kth.se/~viggo/wwwcompendium/node269.html) | node269.html | primary_catalog_entry_inspected |
| `ck:node270` | [MINIMUM PHYLOGENETIC TREE DISTANCE](https://www.csc.kth.se/~viggo/wwwcompendium/node270.html) | node270.html | primary_catalog_entry_inspected |
| `ck:node271` | [MAXIMUM FREQUENCY ALLOCATION](https://www.csc.kth.se/~viggo/wwwcompendium/node271.html) | node271.html | primary_catalog_entry_inspected |
| `ck:node272` | [MINIMUM RED-BLUE SEPARATION](https://www.csc.kth.se/~viggo/wwwcompendium/node272.html) | node272.html | primary_catalog_entry_inspected |
| `ck:node273` | [MINIMUM NUMERICAL TAXONOMY](https://www.csc.kth.se/~viggo/wwwcompendium/node273.html) | node273.html | primary_catalog_entry_inspected |
| `ck:node274` | [MINIMUM RING LOADING](https://www.csc.kth.se/~viggo/wwwcompendium/node274.html) | node274.html | primary_catalog_entry_inspected |

### Liverpool annotated list

| ID | Problem or family | Locator | Evidence status |
|---|---|---|---|
| `liv:001` | [3-Satisfiability (3-SAT) [LO2]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 1 | primary_teaching_catalog_entry_inspected |
| `liv:002` | [Graph 3-Colourability (3-COL) [GT4]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 2 | primary_teaching_catalog_entry_inspected |
| `liv:003` | [Monochromatic triangle [GT6]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 3 | primary_teaching_catalog_entry_inspected |
| `liv:004` | [Clique [GT19]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 4 | primary_teaching_catalog_entry_inspected |
| `liv:005` | [Bipartite Subgraph [GT25]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 5 | primary_teaching_catalog_entry_inspected |
| `liv:006` | [Vertex Cover [GT1]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 6 | primary_teaching_catalog_entry_inspected |
| `liv:007` | [Chromatic Index (Edge Colouring) [OPEN5]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 7 | primary_teaching_catalog_entry_inspected |
| `liv:008` | [Multiprocessor Scheduling [SS8]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 8 | primary_teaching_catalog_entry_inspected |
| `liv:009` | [Comparative Divisibility [AN4]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 9 | primary_teaching_catalog_entry_inspected |
| `liv:010` | [Cyclic Ordering [MS2]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 10 | primary_teaching_catalog_entry_inspected |
| `liv:011` | [Quadratic Diophantine Equations [AN8]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 11 | primary_teaching_catalog_entry_inspected |
| `liv:012` | [Maximum 2-Satisfiability [LO5]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 12 | primary_teaching_catalog_entry_inspected |
| `liv:013` | [Register Sufficiency [PO1]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 13 | primary_teaching_catalog_entry_inspected |
| `liv:014` | [Central Slice of Half-Clique](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 14 | primary_teaching_catalog_entry_inspected |
| `liv:015` | [Decision Tree [MS15]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 15 | primary_teaching_catalog_entry_inspected |
| `liv:016` | [Shortest Common Superstring [SR9]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 16 | primary_teaching_catalog_entry_inspected |
| `liv:017` | [Longest Circuit [ND28]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 17 | primary_teaching_catalog_entry_inspected |
| `liv:018` | [Kernel [GT57]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 18 | primary_teaching_catalog_entry_inspected |
| `liv:019` | [k -Closure [GT58]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 19 | primary_teaching_catalog_entry_inspected |
| `liv:020` | [Bandwidth [GT40]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 20 | primary_teaching_catalog_entry_inspected |
| `liv:021` | [Maximum Leaf Spanning Tree [ND2]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 21 | primary_teaching_catalog_entry_inspected |
| `liv:022` | [Independent Set [GT20]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 22 | primary_teaching_catalog_entry_inspected |
| `liv:023` | [Degree Constrained Spanning Tree [ND1]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 23 | primary_teaching_catalog_entry_inspected |
| `liv:024` | [Hamiltonian Path [GT39]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 24 | primary_teaching_catalog_entry_inspected |
| `liv:025` | [Graph Partitioning [ND14]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 25 | primary_teaching_catalog_entry_inspected |
| `liv:026` | [Cubic Subgraph [GT32]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 26 | primary_teaching_catalog_entry_inspected |
| `liv:027` | [Travelling Salesman [ND22]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 27 | primary_teaching_catalog_entry_inspected |
| `liv:028` | [Steiner Tree in Bipartite Graphs [ND12a]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 28 | primary_teaching_catalog_entry_inspected |
| `liv:029` | [Bounded Diameter Spanning Tree [ND4]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 29 | primary_teaching_catalog_entry_inspected |
| `liv:030` | [Optimal Linear Arrangement [GT42]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 30 | primary_teaching_catalog_entry_inspected |
| `liv:031` | [Dominating Set [GT2]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 31 | primary_teaching_catalog_entry_inspected |
| `liv:032` | [Path with Forbidden Pairs [GT54]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 32 | primary_teaching_catalog_entry_inspected |
| `liv:033` | [Oriented Diameter [GT64]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 33 | primary_teaching_catalog_entry_inspected |
| `liv:034` | [Rural Postman [ND27]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 34 | primary_teaching_catalog_entry_inspected |
| `liv:035` | [Longest Path [ND29]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 35 | primary_teaching_catalog_entry_inspected |
| `liv:036` | [3 -Dimensional Matching ( 3DM ) [SP1]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 36 | primary_teaching_catalog_entry_inspected |
| `liv:037` | [Set Splitting [SP4]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 37 | primary_teaching_catalog_entry_inspected |
| `liv:038` | [Set Packing [SP3]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 38 | primary_teaching_catalog_entry_inspected |
| `liv:039` | [Exact Cover by 3-Sets ( X3C ) [SP2]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 39 | primary_teaching_catalog_entry_inspected |
| `liv:040` | [Minimum Cover [SP5]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 40 | primary_teaching_catalog_entry_inspected |
| `liv:041` | [Partition [SP12]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 41 | primary_teaching_catalog_entry_inspected |
| `liv:042` | [Subset Sum [SP13]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 42 | primary_teaching_catalog_entry_inspected |
| `liv:043` | [Comparative Containment [SP10]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 43 | primary_teaching_catalog_entry_inspected |
| `liv:044` | [Minimum Test Set [SP6]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 44 | primary_teaching_catalog_entry_inspected |
| `liv:045` | [Minimum Sum of Squares [SP19]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 45 | primary_teaching_catalog_entry_inspected |
| `liv:046` | [3 -Partition [SP15]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 46 | primary_teaching_catalog_entry_inspected |
| `liv:047` | [Subset Product [SP14]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 47 | primary_teaching_catalog_entry_inspected |
| `liv:048` | [Bin Packing [SR1]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 48 | primary_teaching_catalog_entry_inspected |
| `liv:049` | [Hitting String [SR12]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 49 | primary_teaching_catalog_entry_inspected |
| `liv:050` | [Rectilinear Picture Compression [SR25]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 50 | primary_teaching_catalog_entry_inspected |
| `liv:051` | [Sequencing with Release Times and Deadlines [SS1]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 51 | primary_teaching_catalog_entry_inspected |
| `liv:052` | [Precedence Constrained Scheduling [SS9]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 52 | primary_teaching_catalog_entry_inspected |
| `liv:053` | [Quadratic Congruences [AN1]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 53 | primary_teaching_catalog_entry_inspected |
| `liv:054` | [Square-Tiling [GP13]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 54 | primary_teaching_catalog_entry_inspected |
| `liv:055` | [Crossword Puzzle Construction [GP14]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 55 | primary_teaching_catalog_entry_inspected |
| `liv:056` | [Disjunctive non-tautology [LO8]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 56 | primary_teaching_catalog_entry_inspected |
| `liv:057` | [Simultaneous incongruences [AN2]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 57 | primary_teaching_catalog_entry_inspected |
| `liv:058` | [Betweenness [MS1]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 58 | primary_teaching_catalog_entry_inspected |
| `liv:059` | [Minimum weight and/or graph solution [MS16]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 59 | primary_teaching_catalog_entry_inspected |
| `liv:060` | [Fault-detection in directed graphs. [MS18]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 60 | primary_teaching_catalog_entry_inspected |
| `liv:061` | [Minimum Broadcast Time. [ND49]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 61 | primary_teaching_catalog_entry_inspected |
| `liv:062` | [Disjoint Connecting Paths [ND40]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 62 | primary_teaching_catalog_entry_inspected |
| `liv:063` | [Shortest Weight-Constrained Path [ND30]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 63 | primary_teaching_catalog_entry_inspected |
| `liv:064` | [Minimum Maximal Matching [GT10]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 64 | primary_teaching_catalog_entry_inspected |
| `liv:065` | [Partition into Triangles [GT11]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 65 | primary_teaching_catalog_entry_inspected |
| `liv:066` | [Partition into Forests [GT14]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 66 | primary_teaching_catalog_entry_inspected |
| `liv:067` | [Partition into Cliques [GT15]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 67 | primary_teaching_catalog_entry_inspected |
| `liv:068` | [Partition into Perfect Matchings [GT16]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 68 | primary_teaching_catalog_entry_inspected |
| `liv:069` | [Covering by cliques [GT17]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 69 | primary_teaching_catalog_entry_inspected |
| `liv:070` | [Degree-bounded connected subgraph [GT26]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 70 | primary_teaching_catalog_entry_inspected |
| `liv:071` | [Uniconnected subgraph [GT30]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 71 | primary_teaching_catalog_entry_inspected |
| `liv:072` | [Minimum k -connected subgraph [GT31]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 72 | primary_teaching_catalog_entry_inspected |
| `liv:073` | [Minimum cut linear arrangement [GT44]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 73 | primary_teaching_catalog_entry_inspected |
| `liv:074` | [Consecutive Sets [SR18]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 74 | primary_teaching_catalog_entry_inspected |
| `liv:075` | [Multiple choice matching [GT55]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 75 | primary_teaching_catalog_entry_inspected |
| `liv:076` | [Path distinguishers [GT60]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 76 | primary_teaching_catalog_entry_inspected |
| `liv:077` | [Nestril-Rodl dimension [GT62]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 77 | primary_teaching_catalog_entry_inspected |
| `liv:078` | [Shortest total path length spanning tree [ND3]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 78 | primary_teaching_catalog_entry_inspected |
| `liv:079` | [Induced Path [GT23]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 79 | primary_teaching_catalog_entry_inspected |
| `liv:080` | [Bounded Component Spanning Forest [ND10]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 80 | primary_teaching_catalog_entry_inspected |
| `liv:081` | [Maximum subgraph matching [GT50]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 81 | primary_teaching_catalog_entry_inspected |
| `liv:082` | [Numerical 3-dimensional matching [SP16]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 82 | primary_teaching_catalog_entry_inspected |
| `liv:083` | [Open Hemisphere [MP6]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 83 | primary_teaching_catalog_entry_inspected |
| `liv:084` | [Largest Common Subgraph [GT49]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 84 | primary_teaching_catalog_entry_inspected |
| `liv:085` | [Clustering [MS9]](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 85 | primary_teaching_catalog_entry_inspected |
| `liv:086` | [Protein Folding](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 86 | primary_teaching_catalog_entry_inspected |
| `liv:087` | [Hamming Centre](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 87 | primary_teaching_catalog_entry_inspected |
| `liv:088` | [2-Spanner](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html) | Number 88 | primary_teaching_catalog_entry_inspected |

### CSPLib

| ID | Problem or family | Locator | Evidence status |
|---|---|---|---|
| `csplib:prob001` | [Car Sequencing](https://www.csplib.org/Problems/prob001) | prob001 | primary_index_only |
| `csplib:prob002` | [Template Design](https://www.csplib.org/Problems/prob002) | prob002 | primary_index_only |
| `csplib:prob003` | [Quasigroup Existence](https://www.csplib.org/Problems/prob003) | prob003 | primary_index_only |
| `csplib:prob004` | [Mystery Shopper](https://www.csplib.org/Problems/prob004) | prob004 | primary_index_only |
| `csplib:prob005` | [Low Autocorrelation Binary Sequences](https://www.csplib.org/Problems/prob005) | prob005 | primary_index_only |
| `csplib:prob006` | [Golomb rulers](https://www.csplib.org/Problems/prob006) | prob006 | primary_index_only |
| `csplib:prob007` | [All-Interval Series](https://www.csplib.org/Problems/prob007) | prob007 | primary_index_only |
| `csplib:prob008` | [Vessel Loading](https://www.csplib.org/Problems/prob008) | prob008 | primary_index_only |
| `csplib:prob009` | [Perfect Square Placement](https://www.csplib.org/Problems/prob009) | prob009 | primary_index_only |
| `csplib:prob010` | [Social Golfers Problem](https://www.csplib.org/Problems/prob010) | prob010 | primary_index_only |
| `csplib:prob011` | [ACC Basketball Schedule](https://www.csplib.org/Problems/prob011) | prob011 | primary_index_only |
| `csplib:prob012` | [Nonogram](https://www.csplib.org/Problems/prob012) | prob012 | primary_index_only |
| `csplib:prob013` | [Progressive Party Problem](https://www.csplib.org/Problems/prob013) | prob013 | primary_index_only |
| `csplib:prob014` | [Solitaire Battleships](https://www.csplib.org/Problems/prob014) | prob014 | primary_index_only |
| `csplib:prob015` | [Schur's Lemma](https://www.csplib.org/Problems/prob015) | prob015 | primary_index_only |
| `csplib:prob016` | [Traffic Lights](https://www.csplib.org/Problems/prob016) | prob016 | primary_index_only |
| `csplib:prob017` | [Ramsey Numbers](https://www.csplib.org/Problems/prob017) | prob017 | primary_index_only |
| `csplib:prob018` | [Water Bucket Problem](https://www.csplib.org/Problems/prob018) | prob018 | primary_index_only |
| `csplib:prob019` | [Magic Squares and Sequences](https://www.csplib.org/Problems/prob019) | prob019 | primary_index_only |
| `csplib:prob020` | [Darts Tournament](https://www.csplib.org/Problems/prob020) | prob020 | primary_index_only |
| `csplib:prob021` | [Crossfigures](https://www.csplib.org/Problems/prob021) | prob021 | primary_index_only |
| `csplib:prob022` | [Bus Driver Scheduling](https://www.csplib.org/Problems/prob022) | prob022 | primary_index_only |
| `csplib:prob023` | [Magic Hexagon](https://www.csplib.org/Problems/prob023) | prob023 | primary_index_only |
| `csplib:prob024` | [Langford's number problem](https://www.csplib.org/Problems/prob024) | prob024 | primary_index_only |
| `csplib:prob025` | [Lam's Problem](https://www.csplib.org/Problems/prob025) | prob025 | primary_index_only |
| `csplib:prob026` | [Sports Tournament Scheduling](https://www.csplib.org/Problems/prob026) | prob026 | primary_index_only |
| `csplib:prob027` | [Alien Tiles Problem](https://www.csplib.org/Problems/prob027) | prob027 | primary_index_only |
| `csplib:prob028` | [Balanced Incomplete Block Designs](https://www.csplib.org/Problems/prob028) | prob028 | primary_index_only |
| `csplib:prob029` | [Prime queen attacking problem](https://www.csplib.org/Problems/prob029) | prob029 | primary_index_only |
| `csplib:prob030` | [Balanced Academic Curriculum Problem (BACP)](https://www.csplib.org/Problems/prob030) | prob030 | primary_index_only |
| `csplib:prob031` | [Rack Configuration Problem](https://www.csplib.org/Problems/prob031) | prob031 | primary_index_only |
| `csplib:prob032` | [Maximum density still life](https://www.csplib.org/Problems/prob032) | prob032 | primary_index_only |
| `csplib:prob033` | [Word Design for DNA Computing on Surfaces](https://www.csplib.org/Problems/prob033) | prob033 | primary_index_only |
| `csplib:prob034` | [Warehouse Location Problem](https://www.csplib.org/Problems/prob034) | prob034 | primary_index_only |
| `csplib:prob035` | [Molnar's Problem](https://www.csplib.org/Problems/prob035) | prob035 | primary_index_only |
| `csplib:prob036` | [Fixed Length Error Correcting Codes](https://www.csplib.org/Problems/prob036) | prob036 | primary_index_only |
| `csplib:prob037` | [Peg Solitaire](https://www.csplib.org/Problems/prob037) | prob037 | primary_index_only |
| `csplib:prob038` | [Steel Mill Slab Design](https://www.csplib.org/Problems/prob038) | prob038 | primary_index_only |
| `csplib:prob039` | [The Rehearsal Problem](https://www.csplib.org/Problems/prob039) | prob039 | primary_index_only |
| `csplib:prob040` | [A Distribution Problem with Wagner-Whitin Costs](https://www.csplib.org/Problems/prob040) | prob040 | primary_index_only |
| `csplib:prob041` | [The n-Fractions Puzzle](https://www.csplib.org/Problems/prob041) | prob041 | primary_index_only |
| `csplib:prob042` | [diagnosis](https://www.csplib.org/Problems/prob042) | prob042 | primary_index_only |
| `csplib:prob043` | [differential diagnosis](https://www.csplib.org/Problems/prob043) | prob043 | primary_index_only |
| `csplib:prob044` | [Steiner triple systems](https://www.csplib.org/Problems/prob044) | prob044 | primary_index_only |
| `csplib:prob045` | [The Covering Array Problem](https://www.csplib.org/Problems/prob045) | prob045 | primary_index_only |
| `csplib:prob046` | [Meeting Scheduling](https://www.csplib.org/Problems/prob046) | prob046 | primary_index_only |
| `csplib:prob047` | [Supply Chain Coordinations](https://www.csplib.org/Problems/prob047) | prob047 | primary_index_only |
| `csplib:prob048` | [Minimum Energy Broadcast (MEB)](https://www.csplib.org/Problems/prob048) | prob048 | primary_index_only |
| `csplib:prob049` | [Number Partitioning](https://www.csplib.org/Problems/prob049) | prob049 | primary_index_only |
| `csplib:prob050` | [Diamond-free Degree Sequences](https://www.csplib.org/Problems/prob050) | prob050 | primary_index_only |
| `csplib:prob051` | [Tank Allocation](https://www.csplib.org/Problems/prob051) | prob051 | primary_index_only |
| `csplib:prob052` | [Extremal Graphs with Small Girth](https://www.csplib.org/Problems/prob052) | prob052 | primary_index_only |
| `csplib:prob053` | [Graceful Graphs](https://www.csplib.org/Problems/prob053) | prob053 | primary_index_only |
| `csplib:prob054` | [N-Queens](https://www.csplib.org/Problems/prob054) | prob054 | primary_index_only |
| `csplib:prob055` | [Equidistant Frequency Permutation Arrays](https://www.csplib.org/Problems/prob055) | prob055 | primary_index_only |
| `csplib:prob056` | [Synchronous Optical Networking (SONET) Problem](https://www.csplib.org/Problems/prob056) | prob056 | primary_index_only |
| `csplib:prob057` | [Killer Sudoku](https://www.csplib.org/Problems/prob057) | prob057 | primary_index_only |
| `csplib:prob058` | [Discrete Lot Sizing Problem](https://www.csplib.org/Problems/prob058) | prob058 | primary_index_only |
| `csplib:prob059` | [Energy-Cost Aware Scheduling](https://www.csplib.org/Problems/prob059) | prob059 | primary_index_only |
| `csplib:prob060` | [Ridesharing](https://www.csplib.org/Problems/prob060) | prob060 | primary_index_only |
| `csplib:prob061` | [Resource-Constrained Project Scheduling Problem (RCPSP)](https://www.csplib.org/Problems/prob061) | prob061 | primary_index_only |
| `csplib:prob062` | [Interview Assignment Problem](https://www.csplib.org/Problems/prob062) | prob062 | primary_index_only |
| `csplib:prob063` | [Winner Determination Problem (Combinatorial Auction)](https://www.csplib.org/Problems/prob063) | prob063 | primary_index_only |
| `csplib:prob064` | [Generalised Balanced Academic Curriculum Problem](https://www.csplib.org/Problems/prob064) | prob064 | primary_index_only |
| `csplib:prob065` | [Optimal Financial Portfolio Design](https://www.csplib.org/Problems/prob065) | prob065 | primary_index_only |
| `csplib:prob066` | [Distance-Based Constrained Clustering](https://www.csplib.org/Problems/prob066) | prob066 | primary_index_only |
| `csplib:prob067` | [Quasigroup Completion](https://www.csplib.org/Problems/prob067) | prob067 | primary_index_only |
| `csplib:prob068` | [Traveling Tournament Problem with Predefined Venues (TTPPV)](https://www.csplib.org/Problems/prob068) | prob068 | primary_index_only |
| `csplib:prob069` | [Balanced Nursing Workload Problem](https://www.csplib.org/Problems/prob069) | prob069 | primary_index_only |
| `csplib:prob070` | [Distributed Channel Assignment Problem](https://www.csplib.org/Problems/prob070) | prob070 | primary_index_only |
| `csplib:prob071` | [Diameter and Degree Bounded Network Design Problem](https://www.csplib.org/Problems/prob071) | prob071 | primary_index_only |
| `csplib:prob072` | [Target Tracking in Distributed Sensor Network](https://www.csplib.org/Problems/prob072) | prob072 | primary_index_only |
| `csplib:prob073` | [Test Scheduling Problem](https://www.csplib.org/Problems/prob073) | prob073 | primary_index_only |
| `csplib:prob074` | [Maximum Clique](https://www.csplib.org/Problems/prob074) | prob074 | primary_index_only |
| `csplib:prob075` | [Product Matrix Travelling Salesman Problem](https://www.csplib.org/Problems/prob075) | prob075 | primary_index_only |
| `csplib:prob076` | [Costas Arrays](https://www.csplib.org/Problems/prob076) | prob076 | primary_index_only |
| `csplib:prob077` | [Stochastic Assignment and Scheduling Problem](https://www.csplib.org/Problems/prob077) | prob077 | primary_index_only |
| `csplib:prob078` | [Train Traffic Rescheduling](https://www.csplib.org/Problems/prob078) | prob078 | primary_index_only |
| `csplib:prob079` | [n-Queens Completion Problem and Excluded Diagonals n-Queens Problem](https://www.csplib.org/Problems/prob079) | prob079 | primary_index_only |
| `csplib:prob080` | [Blocked n-Queens Problem](https://www.csplib.org/Problems/prob080) | prob080 | primary_index_only |
| `csplib:prob081` | [Black Hole](https://www.csplib.org/Problems/prob081) | prob081 | primary_index_only |
| `csplib:prob082` | [Patient Transportation Problem](https://www.csplib.org/Problems/prob082) | prob082 | primary_index_only |
| `csplib:prob083` | [Transshipment problem](https://www.csplib.org/Problems/prob083) | prob083 | primary_index_only |
| `csplib:prob084` | [2cc Hadamard matrix Legendre pairs](https://www.csplib.org/Problems/prob084) | prob084 | primary_index_only |
| `csplib:prob085` | [Bookshelves](https://www.csplib.org/Problems/prob085) | prob085 | primary_index_only |
| `csplib:prob086` | [Capacitated Vehicle Routing Problem](https://www.csplib.org/Problems/prob086) | prob086 | primary_index_only |
| `csplib:prob087` | [Rotating Rostering Problem](https://www.csplib.org/Problems/prob087) | prob087 | primary_index_only |
| `csplib:prob088` | [Plotting](https://www.csplib.org/Problems/prob088) | prob088 | primary_index_only |
| `csplib:prob089` | [Medical Appointment Scheduling Problem (MASP)](https://www.csplib.org/Problems/prob089) | prob089 | primary_index_only |
| `csplib:prob090` | [Wordpress application deployment in the Cloud](https://www.csplib.org/Problems/prob090) | prob090 | primary_index_only |
| `csplib:prob091` | [Medical Appointment Sequence Scheduling Problem (MASSP)](https://www.csplib.org/Problems/prob091) | prob091 | primary_index_only |
| `csplib:prob092` | [Half-block School Timetabling](https://www.csplib.org/Problems/prob092) | prob092 | primary_index_only |
| `csplib:prob110` | [Peaceably Co-existing Armies of Queens](https://www.csplib.org/Problems/prob110) | prob110 | primary_index_only |
| `csplib:prob115` | [Tail Assignment](https://www.csplib.org/Problems/prob115) | prob115 | primary_index_only |
| `csplib:prob116` | [Vellino's Problem](https://www.csplib.org/Problems/prob116) | prob116 | primary_index_only |
| `csplib:prob131` | [Production Line Sequencing](https://www.csplib.org/Problems/prob131) | prob131 | primary_index_only |
| `csplib:prob132` | [A Layout Problem](https://www.csplib.org/Problems/prob132) | prob132 | primary_index_only |
| `csplib:prob133` | [Knapsack Problem](https://www.csplib.org/Problems/prob133) | prob133 | primary_index_only |

### GJ contributed extraction

| ID | Problem or family | Locator | Evidence status |
|---|---|---|---|
| `gj-discovery:P01` | [Directed Hamiltonian Path](https://github.com/CodingThrust/problem-reductions/issues/183) | P01 | secondary_discovery_only |
| `gj-discovery:P02` | [Hamiltonian Path Between Two Points](https://github.com/CodingThrust/problem-reductions/issues/183) | P02 | secondary_discovery_only |
| `gj-discovery:P03` | [Bounded Degree Spanning Tree](https://github.com/CodingThrust/problem-reductions/issues/183) | P03 | secondary_discovery_only |
| `gj-discovery:P04` | [Minimum Equivalent Digraph](https://github.com/CodingThrust/problem-reductions/issues/183) | P04 | secondary_discovery_only |
| `gj-discovery:P05` | [Sequencing Within Intervals](https://github.com/CodingThrust/problem-reductions/issues/183) | P05 | secondary_discovery_only |
| `gj-discovery:P06` | [Minimum Test Collection](https://github.com/CodingThrust/problem-reductions/issues/183) | P06 | secondary_discovery_only |
| `gj-discovery:P07` | [Minimum Tardiness Sequencing](https://github.com/CodingThrust/problem-reductions/issues/183) | P07 | secondary_discovery_only |
| `gj-discovery:P08` | [Exact Cover By4Sets](https://github.com/CodingThrust/problem-reductions/issues/183) | P08 | secondary_discovery_only |
| `gj-discovery:P09` | [Graph3Colorability](https://github.com/CodingThrust/problem-reductions/issues/183) | P09 | secondary_discovery_only |
| `gj-discovery:P10` | [Partition Into Paths Of Length2](https://github.com/CodingThrust/problem-reductions/issues/183) | P10 | secondary_discovery_only |
| `gj-discovery:P11` | [Star Free Regular Expression Inequivalence](https://github.com/CodingThrust/problem-reductions/issues/183) | P11 | secondary_discovery_only |
| `gj-discovery:P12` | [Vertex Cover](https://github.com/CodingThrust/problem-reductions/issues/183) | GT1 | secondary_discovery_only |
| `gj-discovery:P13` | [Dominating Set](https://github.com/CodingThrust/problem-reductions/issues/183) | GT2 | secondary_discovery_only |
| `gj-discovery:P14` | [Domatic Number](https://github.com/CodingThrust/problem-reductions/issues/183) | GT3 | secondary_discovery_only |
| `gj-discovery:P15` | [Graph KColorability(chromatic Number)](https://github.com/CodingThrust/problem-reductions/issues/183) | GT4 | secondary_discovery_only |
| `gj-discovery:P16` | [Achromatic Number](https://github.com/CodingThrust/problem-reductions/issues/183) | GT5 | secondary_discovery_only |
| `gj-discovery:P17` | [Monochromatic Triangle](https://github.com/CodingThrust/problem-reductions/issues/183) | GT6 | secondary_discovery_only |
| `gj-discovery:P18` | [Feedback Vertex Set](https://github.com/CodingThrust/problem-reductions/issues/183) | GT7 | secondary_discovery_only |
| `gj-discovery:P19` | [Feedback Arc Set](https://github.com/CodingThrust/problem-reductions/issues/183) | GT8 | secondary_discovery_only |
| `gj-discovery:P20` | [Partial Feedback Edge Set](https://github.com/CodingThrust/problem-reductions/issues/183) | GT9 | secondary_discovery_only |
| `gj-discovery:P21` | [Minimum Maximal Matching](https://github.com/CodingThrust/problem-reductions/issues/183) | GT10 | secondary_discovery_only |
| `gj-discovery:P22` | [Partition Into Triangles](https://github.com/CodingThrust/problem-reductions/issues/183) | GT11 | secondary_discovery_only |
| `gj-discovery:P23` | [Partition Into Isomorphic Subgraphs](https://github.com/CodingThrust/problem-reductions/issues/183) | GT12 | secondary_discovery_only |
| `gj-discovery:P24` | [Partition Into Hamiltonian Subgraphs](https://github.com/CodingThrust/problem-reductions/issues/183) | GT13 | secondary_discovery_only |
| `gj-discovery:P25` | [Partition Into Forests](https://github.com/CodingThrust/problem-reductions/issues/183) | GT14 | secondary_discovery_only |
| `gj-discovery:P26` | [Partition Into Cliques](https://github.com/CodingThrust/problem-reductions/issues/183) | GT15 | secondary_discovery_only |
| `gj-discovery:P27` | [Partition Into Perfect Matchings](https://github.com/CodingThrust/problem-reductions/issues/183) | GT16 | secondary_discovery_only |
| `gj-discovery:P28` | [Covering By Cliques](https://github.com/CodingThrust/problem-reductions/issues/183) | GT17 | secondary_discovery_only |
| `gj-discovery:P29` | [Covering By Complete Bipartite Subgraphs](https://github.com/CodingThrust/problem-reductions/issues/183) | GT18 | secondary_discovery_only |
| `gj-discovery:P30` | [Clique](https://github.com/CodingThrust/problem-reductions/issues/183) | GT19 | secondary_discovery_only |
| `gj-discovery:P31` | [Independent Set](https://github.com/CodingThrust/problem-reductions/issues/183) | GT20 | secondary_discovery_only |
| `gj-discovery:P32` | [Induced Subgraph With PropertyΠ(*)](https://github.com/CodingThrust/problem-reductions/issues/183) | GT21 | secondary_discovery_only |
| `gj-discovery:P33` | [Induced Connected Subgraph With PropertyΠ(*)](https://github.com/CodingThrust/problem-reductions/issues/183) | GT22 | secondary_discovery_only |
| `gj-discovery:P34` | [Induced Path](https://github.com/CodingThrust/problem-reductions/issues/183) | GT23 | secondary_discovery_only |
| `gj-discovery:P35` | [Balanced Complete Bipartite Subgraph](https://github.com/CodingThrust/problem-reductions/issues/183) | GT24 | secondary_discovery_only |
| `gj-discovery:P36` | [Bipartite Subgraph](https://github.com/CodingThrust/problem-reductions/issues/183) | GT25 | secondary_discovery_only |
| `gj-discovery:P37` | [Degree Bounded Connected Subgraph](https://github.com/CodingThrust/problem-reductions/issues/183) | GT26 | secondary_discovery_only |
| `gj-discovery:P38` | [Planar Subgraph](https://github.com/CodingThrust/problem-reductions/issues/183) | GT27 | secondary_discovery_only |
| `gj-discovery:P39` | [Edge Subgraph](https://github.com/CodingThrust/problem-reductions/issues/183) | GT28 | secondary_discovery_only |
| `gj-discovery:P40` | [Transitive Subgraph](https://github.com/CodingThrust/problem-reductions/issues/183) | GT29 | secondary_discovery_only |
| `gj-discovery:P41` | [Uniconnected Subgraph](https://github.com/CodingThrust/problem-reductions/issues/183) | GT30 | secondary_discovery_only |
| `gj-discovery:P42` | [Minimum KConnected Subgraph](https://github.com/CodingThrust/problem-reductions/issues/183) | GT31 | secondary_discovery_only |
| `gj-discovery:P43` | [Cubic Subgraph](https://github.com/CodingThrust/problem-reductions/issues/183) | GT32 | secondary_discovery_only |
| `gj-discovery:P44` | [Minimum Equivalent Digraph](https://github.com/CodingThrust/problem-reductions/issues/183) | GT33 | secondary_discovery_only |
| `gj-discovery:P45` | [Hamiltonian Completion](https://github.com/CodingThrust/problem-reductions/issues/183) | GT34 | secondary_discovery_only |
| `gj-discovery:P46` | [Interval Graph Completion](https://github.com/CodingThrust/problem-reductions/issues/183) | GT35 | secondary_discovery_only |
| `gj-discovery:P47` | [Path Graph Completion](https://github.com/CodingThrust/problem-reductions/issues/183) | GT36 | secondary_discovery_only |
| `gj-discovery:P48` | [Hamiltonian Circuit](https://github.com/CodingThrust/problem-reductions/issues/183) | GT37 | secondary_discovery_only |
| `gj-discovery:P49` | [Directed Hamiltonian Circuit](https://github.com/CodingThrust/problem-reductions/issues/183) | GT38 | secondary_discovery_only |
| `gj-discovery:P50` | [Hamiltonian Path](https://github.com/CodingThrust/problem-reductions/issues/183) | GT39 | secondary_discovery_only |
| `gj-discovery:P51` | [Bandwidth](https://github.com/CodingThrust/problem-reductions/issues/183) | GT40 | secondary_discovery_only |
| `gj-discovery:P52` | [Directed Bandwidth](https://github.com/CodingThrust/problem-reductions/issues/183) | GT41 | secondary_discovery_only |
| `gj-discovery:P53` | [Optimal Linear Arrangement](https://github.com/CodingThrust/problem-reductions/issues/183) | GT42 | secondary_discovery_only |
| `gj-discovery:P54` | [Directed Optimal Linear Arrangement](https://github.com/CodingThrust/problem-reductions/issues/183) | GT43 | secondary_discovery_only |
| `gj-discovery:P55` | [Minimum Cut Linear Arrangement](https://github.com/CodingThrust/problem-reductions/issues/183) | GT44 | secondary_discovery_only |
| `gj-discovery:P56` | [Rooted Tree Arrangement](https://github.com/CodingThrust/problem-reductions/issues/183) | GT45 | secondary_discovery_only |
| `gj-discovery:P57` | [Directed Elimination Ordering](https://github.com/CodingThrust/problem-reductions/issues/183) | GT46 | secondary_discovery_only |
| `gj-discovery:P58` | [Elimination Degree Sequence](https://github.com/CodingThrust/problem-reductions/issues/183) | GT47 | secondary_discovery_only |
| `gj-discovery:P59` | [Subgraph Isomorphism](https://github.com/CodingThrust/problem-reductions/issues/183) | GT48 | secondary_discovery_only |
| `gj-discovery:P60` | [Largest Common Subgraph](https://github.com/CodingThrust/problem-reductions/issues/183) | GT49 | secondary_discovery_only |
| `gj-discovery:P61` | [Maximum Subgraph Matching](https://github.com/CodingThrust/problem-reductions/issues/183) | GT50 | secondary_discovery_only |
| `gj-discovery:P62` | [Graph Contractability](https://github.com/CodingThrust/problem-reductions/issues/183) | GT51 | secondary_discovery_only |
| `gj-discovery:P63` | [Graph Homomorphism](https://github.com/CodingThrust/problem-reductions/issues/183) | GT52 | secondary_discovery_only |
| `gj-discovery:P64` | [Digraph DMorphism](https://github.com/CodingThrust/problem-reductions/issues/183) | GT53 | secondary_discovery_only |
| `gj-discovery:P65` | [Path With Forbidden Pairs](https://github.com/CodingThrust/problem-reductions/issues/183) | GT54 | secondary_discovery_only |
| `gj-discovery:P66` | [Multiple Choice Matching](https://github.com/CodingThrust/problem-reductions/issues/183) | GT55 | secondary_discovery_only |
| `gj-discovery:P67` | [Graph Grundy Numbering](https://github.com/CodingThrust/problem-reductions/issues/183) | GT56 | secondary_discovery_only |
| `gj-discovery:P68` | [Kernel](https://github.com/CodingThrust/problem-reductions/issues/183) | GT57 | secondary_discovery_only |
| `gj-discovery:P69` | [KClosure](https://github.com/CodingThrust/problem-reductions/issues/183) | GT58 | secondary_discovery_only |
| `gj-discovery:P70` | [Intersection Graph Basis](https://github.com/CodingThrust/problem-reductions/issues/183) | GT59 | secondary_discovery_only |
| `gj-discovery:P71` | [Path Distinguishers](https://github.com/CodingThrust/problem-reductions/issues/183) | GT60 | secondary_discovery_only |
| `gj-discovery:P72` | [Metric Dimension](https://github.com/CodingThrust/problem-reductions/issues/183) | GT61 | secondary_discovery_only |
| `gj-discovery:P73` | [Nesetril Rödl Dimension](https://github.com/CodingThrust/problem-reductions/issues/183) | GT62 | secondary_discovery_only |
| `gj-discovery:P74` | [Threshold Number](https://github.com/CodingThrust/problem-reductions/issues/183) | GT63 | secondary_discovery_only |
| `gj-discovery:P75` | [Oriented Diameter](https://github.com/CodingThrust/problem-reductions/issues/183) | GT64 | secondary_discovery_only |
| `gj-discovery:P76` | [Weighted Diameter](https://github.com/CodingThrust/problem-reductions/issues/183) | GT65 | secondary_discovery_only |
| `gj-discovery:P77` | [Degree Constrained Spanning Tree](https://github.com/CodingThrust/problem-reductions/issues/183) | ND1 | secondary_discovery_only |
| `gj-discovery:P78` | [Maximum Leaf Spanning Tree](https://github.com/CodingThrust/problem-reductions/issues/183) | ND2 | secondary_discovery_only |
| `gj-discovery:P79` | [Shortest Total Path Length Spanning Tree](https://github.com/CodingThrust/problem-reductions/issues/183) | ND3 | secondary_discovery_only |
| `gj-discovery:P80` | [Bounded Diameter Spanning Tree](https://github.com/CodingThrust/problem-reductions/issues/183) | ND4 | secondary_discovery_only |
| `gj-discovery:P81` | [Capacitated Spanning Tree](https://github.com/CodingThrust/problem-reductions/issues/183) | ND5 | secondary_discovery_only |
| `gj-discovery:P82` | [Geometric Capacitated Spanning Tree](https://github.com/CodingThrust/problem-reductions/issues/183) | ND6 | secondary_discovery_only |
| `gj-discovery:P83` | [Optimum Communication Spanning Tree](https://github.com/CodingThrust/problem-reductions/issues/183) | ND7 | secondary_discovery_only |
| `gj-discovery:P84` | [Isomorphic Spanning Tree](https://github.com/CodingThrust/problem-reductions/issues/183) | ND8 | secondary_discovery_only |
| `gj-discovery:P85` | [Kth Best Spanning Tree](https://github.com/CodingThrust/problem-reductions/issues/183) | ND9 | secondary_discovery_only |
| `gj-discovery:P86` | [Bounded Component Spanning Forest](https://github.com/CodingThrust/problem-reductions/issues/183) | ND10 | secondary_discovery_only |
| `gj-discovery:P87` | [Multiple Choice Branching](https://github.com/CodingThrust/problem-reductions/issues/183) | ND11 | secondary_discovery_only |
| `gj-discovery:P88` | [Steiner Tree In Graphs](https://github.com/CodingThrust/problem-reductions/issues/183) | ND12 | secondary_discovery_only |
| `gj-discovery:P89` | [Geometric Steiner Tree](https://github.com/CodingThrust/problem-reductions/issues/183) | ND13 | secondary_discovery_only |
| `gj-discovery:P90` | [Graph Partitioning](https://github.com/CodingThrust/problem-reductions/issues/183) | ND14 | secondary_discovery_only |
| `gj-discovery:P91` | [Acyclic Partition](https://github.com/CodingThrust/problem-reductions/issues/183) | ND15 | secondary_discovery_only |
| `gj-discovery:P92` | [Max Cut](https://github.com/CodingThrust/problem-reductions/issues/183) | ND16 | secondary_discovery_only |
| `gj-discovery:P93` | [Minimum Cut Into Bounded Sets](https://github.com/CodingThrust/problem-reductions/issues/183) | ND17 | secondary_discovery_only |
| `gj-discovery:P94` | [Biconnectivity Augmentation](https://github.com/CodingThrust/problem-reductions/issues/183) | ND18 | secondary_discovery_only |
| `gj-discovery:P95` | [Strong Connectivity Augmentation](https://github.com/CodingThrust/problem-reductions/issues/183) | ND19 | secondary_discovery_only |
| `gj-discovery:P96` | [Network Reliability](https://github.com/CodingThrust/problem-reductions/issues/183) | ND20 | secondary_discovery_only |
| `gj-discovery:P97` | [Network Survivability](https://github.com/CodingThrust/problem-reductions/issues/183) | ND21 | secondary_discovery_only |
| `gj-discovery:P98` | [Traveling Salesman](https://github.com/CodingThrust/problem-reductions/issues/183) | ND22 | secondary_discovery_only |
| `gj-discovery:P99` | [Geometric Traveling Salesman](https://github.com/CodingThrust/problem-reductions/issues/183) | ND23 | secondary_discovery_only |
| `gj-discovery:P100` | [Bottleneck Traveling Salesman](https://github.com/CodingThrust/problem-reductions/issues/183) | ND24 | secondary_discovery_only |
| `gj-discovery:P101` | [Chinese Postman For Mixed Graphs](https://github.com/CodingThrust/problem-reductions/issues/183) | ND25 | secondary_discovery_only |
| `gj-discovery:P102` | [Stacker Crane](https://github.com/CodingThrust/problem-reductions/issues/183) | ND26 | secondary_discovery_only |
| `gj-discovery:P103` | [Rural Postman](https://github.com/CodingThrust/problem-reductions/issues/183) | ND27 | secondary_discovery_only |
| `gj-discovery:P104` | [Longest Circuit](https://github.com/CodingThrust/problem-reductions/issues/183) | ND28 | secondary_discovery_only |
| `gj-discovery:P105` | [Longest Path](https://github.com/CodingThrust/problem-reductions/issues/183) | ND29 | secondary_discovery_only |
| `gj-discovery:P106` | [Shortest Weight Constrained Path](https://github.com/CodingThrust/problem-reductions/issues/183) | ND30 | secondary_discovery_only |
| `gj-discovery:P107` | [K^th Shortest Path](https://github.com/CodingThrust/problem-reductions/issues/183) | ND31 | secondary_discovery_only |
| `gj-discovery:P108` | [Minimum Edge Cost Flow](https://github.com/CodingThrust/problem-reductions/issues/183) | ND32 | secondary_discovery_only |
| `gj-discovery:P109` | [Integral Flow With Multipliers](https://github.com/CodingThrust/problem-reductions/issues/183) | ND33 | secondary_discovery_only |
| `gj-discovery:P110` | [Path Constrained Network Flow](https://github.com/CodingThrust/problem-reductions/issues/183) | ND34 | secondary_discovery_only |
| `gj-discovery:P111` | [Integral Flow With Homologous Arcs](https://github.com/CodingThrust/problem-reductions/issues/183) | ND35 | secondary_discovery_only |
| `gj-discovery:P112` | [Integral Flow With Bundles](https://github.com/CodingThrust/problem-reductions/issues/183) | ND36 | secondary_discovery_only |
| `gj-discovery:P113` | [Undirected Flow With Lower Bounds](https://github.com/CodingThrust/problem-reductions/issues/183) | ND37 | secondary_discovery_only |
| `gj-discovery:P114` | [Directed Two Commodity Integral Flow](https://github.com/CodingThrust/problem-reductions/issues/183) | ND38 | secondary_discovery_only |
| `gj-discovery:P115` | [Undirected Two Commodity Integral Flow](https://github.com/CodingThrust/problem-reductions/issues/183) | ND39 | secondary_discovery_only |
| `gj-discovery:P116` | [Disjoint Connecting Paths](https://github.com/CodingThrust/problem-reductions/issues/183) | ND40 | secondary_discovery_only |
| `gj-discovery:P117` | [Maximum Length Bounded Disjoint Paths](https://github.com/CodingThrust/problem-reductions/issues/183) | ND41 | secondary_discovery_only |
| `gj-discovery:P118` | [Maximum Fixed Length Disjoint Paths](https://github.com/CodingThrust/problem-reductions/issues/183) | ND42 | secondary_discovery_only |
| `gj-discovery:P119` | [Quadratic Assignment Problem](https://github.com/CodingThrust/problem-reductions/issues/183) | ND43 | secondary_discovery_only |
| `gj-discovery:P120` | [Minimizing Dummy Activities In Pert Networks](https://github.com/CodingThrust/problem-reductions/issues/183) | ND44 | secondary_discovery_only |
| `gj-discovery:P121` | [Constrained Triangulation](https://github.com/CodingThrust/problem-reductions/issues/183) | ND45 | secondary_discovery_only |
| `gj-discovery:P122` | [Intersection Graph For Segments On AGrid](https://github.com/CodingThrust/problem-reductions/issues/183) | ND46 | secondary_discovery_only |
| `gj-discovery:P123` | [Edge Embedding On AGrid](https://github.com/CodingThrust/problem-reductions/issues/183) | ND47 | secondary_discovery_only |
| `gj-discovery:P124` | [Geometric Connected Dominating Set](https://github.com/CodingThrust/problem-reductions/issues/183) | ND48 | secondary_discovery_only |
| `gj-discovery:P125` | [Minimum Broadcast Time](https://github.com/CodingThrust/problem-reductions/issues/183) | ND49 | secondary_discovery_only |
| `gj-discovery:P126` | [Min Max Multicenter](https://github.com/CodingThrust/problem-reductions/issues/183) | ND50 | secondary_discovery_only |
| `gj-discovery:P127` | [Min Sum Multicenter](https://github.com/CodingThrust/problem-reductions/issues/183) | ND51 | secondary_discovery_only |
| `gj-discovery:P128` | [3Dimensional Matching(3dm)](https://github.com/CodingThrust/problem-reductions/issues/183) | SP1 | secondary_discovery_only |
| `gj-discovery:P129` | [Exact Cover By3Sets(x3c)](https://github.com/CodingThrust/problem-reductions/issues/183) | SP2 | secondary_discovery_only |
| `gj-discovery:P130` | [Set Packing](https://github.com/CodingThrust/problem-reductions/issues/183) | SP3 | secondary_discovery_only |
| `gj-discovery:P131` | [Set Splitting](https://github.com/CodingThrust/problem-reductions/issues/183) | SP4 | secondary_discovery_only |
| `gj-discovery:P132` | [Minimum Cover](https://github.com/CodingThrust/problem-reductions/issues/183) | SP5 | secondary_discovery_only |
| `gj-discovery:P133` | [Minimum Test Set](https://github.com/CodingThrust/problem-reductions/issues/183) | SP6 | secondary_discovery_only |
| `gj-discovery:P134` | [Set Basis](https://github.com/CodingThrust/problem-reductions/issues/183) | SP7 | secondary_discovery_only |
| `gj-discovery:P135` | [Hitting Set](https://github.com/CodingThrust/problem-reductions/issues/183) | SP8 | secondary_discovery_only |
| `gj-discovery:P136` | [Intersection Pattern](https://github.com/CodingThrust/problem-reductions/issues/183) | SP9 | secondary_discovery_only |
| `gj-discovery:P137` | [Comparative Containment](https://github.com/CodingThrust/problem-reductions/issues/183) | SP10 | secondary_discovery_only |
| `gj-discovery:P138` | [3Matroid Intersection](https://github.com/CodingThrust/problem-reductions/issues/183) | SP11 | secondary_discovery_only |
| `gj-discovery:P139` | [Partition](https://github.com/CodingThrust/problem-reductions/issues/183) | SP12 | secondary_discovery_only |
| `gj-discovery:P140` | [Subset Sum](https://github.com/CodingThrust/problem-reductions/issues/183) | SP13 | secondary_discovery_only |
| `gj-discovery:P141` | [Subset Product](https://github.com/CodingThrust/problem-reductions/issues/183) | SP14 | secondary_discovery_only |
| `gj-discovery:P142` | [3Partition](https://github.com/CodingThrust/problem-reductions/issues/183) | SP15 | secondary_discovery_only |
| `gj-discovery:P143` | [Numerical3Dimensional Matching](https://github.com/CodingThrust/problem-reductions/issues/183) | SP16 | secondary_discovery_only |
| `gj-discovery:P144` | [Numerical Matching With Target Sums](https://github.com/CodingThrust/problem-reductions/issues/183) | SP17 | secondary_discovery_only |
| `gj-discovery:P145` | [Expected Component Sum](https://github.com/CodingThrust/problem-reductions/issues/183) | SP18 | secondary_discovery_only |
| `gj-discovery:P146` | [Minimum Sum Of Squares](https://github.com/CodingThrust/problem-reductions/issues/183) | SP19 | secondary_discovery_only |
| `gj-discovery:P147` | [K^th Largest Subset](https://github.com/CodingThrust/problem-reductions/issues/183) | SP20 | secondary_discovery_only |
| `gj-discovery:P148` | [K^th Largest MTuple](https://github.com/CodingThrust/problem-reductions/issues/183) | SP21 | secondary_discovery_only |
| `gj-discovery:P149` | [Bin Packing](https://github.com/CodingThrust/problem-reductions/issues/183) | SR1 | secondary_discovery_only |
| `gj-discovery:P150` | [Dynamic Storage Allocation](https://github.com/CodingThrust/problem-reductions/issues/183) | SR2 | secondary_discovery_only |
| `gj-discovery:P151` | [Pruned Trie Space Minimization](https://github.com/CodingThrust/problem-reductions/issues/183) | SR3 | secondary_discovery_only |
| `gj-discovery:P152` | [Expected Retrieval Cost](https://github.com/CodingThrust/problem-reductions/issues/183) | SR4 | secondary_discovery_only |
| `gj-discovery:P153` | [Rooted Tree Storage Assignment](https://github.com/CodingThrust/problem-reductions/issues/183) | SR5 | secondary_discovery_only |
| `gj-discovery:P154` | [Multiple Copy File Allocation](https://github.com/CodingThrust/problem-reductions/issues/183) | SR6 | secondary_discovery_only |
| `gj-discovery:P155` | [Capacity Assignment](https://github.com/CodingThrust/problem-reductions/issues/183) | SR7 | secondary_discovery_only |
| `gj-discovery:P156` | [Shortest Common Supersequence](https://github.com/CodingThrust/problem-reductions/issues/183) | SR8 | secondary_discovery_only |
| `gj-discovery:P157` | [Shortest Common Superstring](https://github.com/CodingThrust/problem-reductions/issues/183) | SR9 | secondary_discovery_only |
| `gj-discovery:P158` | [Longest Common Subsequence](https://github.com/CodingThrust/problem-reductions/issues/183) | SR10 | secondary_discovery_only |
| `gj-discovery:P159` | [Bounded Post Correspondence Problem](https://github.com/CodingThrust/problem-reductions/issues/183) | SR11 | secondary_discovery_only |
| `gj-discovery:P160` | [Hitting String](https://github.com/CodingThrust/problem-reductions/issues/183) | SR12 | secondary_discovery_only |
| `gj-discovery:P161` | [Sparse Matrix Compression](https://github.com/CodingThrust/problem-reductions/issues/183) | SR13 | secondary_discovery_only |
| `gj-discovery:P162` | [Consecutive Ones Submatrix](https://github.com/CodingThrust/problem-reductions/issues/183) | SR14 | secondary_discovery_only |
| `gj-discovery:P163` | [Consecutive Ones Matrix Partition](https://github.com/CodingThrust/problem-reductions/issues/183) | SR15 | secondary_discovery_only |
| `gj-discovery:P164` | [Consecutive Ones Matrix Augmentation](https://github.com/CodingThrust/problem-reductions/issues/183) | SR16 | secondary_discovery_only |
| `gj-discovery:P165` | [Consecutive Block Minimization](https://github.com/CodingThrust/problem-reductions/issues/183) | SR17 | secondary_discovery_only |
| `gj-discovery:P166` | [Consecutive Sets](https://github.com/CodingThrust/problem-reductions/issues/183) | SR18 | secondary_discovery_only |
| `gj-discovery:P167` | [2Dimensional Consecutive Sets](https://github.com/CodingThrust/problem-reductions/issues/183) | SR19 | secondary_discovery_only |
| `gj-discovery:P168` | [String To String Correction](https://github.com/CodingThrust/problem-reductions/issues/183) | SR20 | secondary_discovery_only |
| `gj-discovery:P169` | [Grouping By Swapping](https://github.com/CodingThrust/problem-reductions/issues/183) | SR21 | secondary_discovery_only |
| `gj-discovery:P170` | [External Macro Data Compression](https://github.com/CodingThrust/problem-reductions/issues/183) | SR22 | secondary_discovery_only |
| `gj-discovery:P171` | [Internal Macro Data Compression](https://github.com/CodingThrust/problem-reductions/issues/183) | SR23 | secondary_discovery_only |
| `gj-discovery:P172` | [Regular Expression Substitution](https://github.com/CodingThrust/problem-reductions/issues/183) | SR24 | secondary_discovery_only |
| `gj-discovery:P173` | [Rectilinear Picture Compression](https://github.com/CodingThrust/problem-reductions/issues/183) | SR25 | secondary_discovery_only |
| `gj-discovery:P174` | [Minimum Cardinality Key](https://github.com/CodingThrust/problem-reductions/issues/183) | SR26 | secondary_discovery_only |
| `gj-discovery:P175` | [Additional Key](https://github.com/CodingThrust/problem-reductions/issues/183) | SR27 | secondary_discovery_only |
| `gj-discovery:P176` | [Prime Attribute Name](https://github.com/CodingThrust/problem-reductions/issues/183) | SR28 | secondary_discovery_only |
| `gj-discovery:P177` | [Boyce Codd Normal Form Violation](https://github.com/CodingThrust/problem-reductions/issues/183) | SR29 | secondary_discovery_only |
| `gj-discovery:P178` | [Conjunctive Query Foldability](https://github.com/CodingThrust/problem-reductions/issues/183) | SR30 | secondary_discovery_only |
| `gj-discovery:P179` | [Conjunctive Boolean Query](https://github.com/CodingThrust/problem-reductions/issues/183) | SR31 | secondary_discovery_only |
| `gj-discovery:P180` | [Tableau Equivalence](https://github.com/CodingThrust/problem-reductions/issues/183) | SR32 | secondary_discovery_only |
| `gj-discovery:P181` | [Serializability Of Database Histories](https://github.com/CodingThrust/problem-reductions/issues/183) | SR33 | secondary_discovery_only |
| `gj-discovery:P182` | [Safety Of Database Transaction Systems(*)](https://github.com/CodingThrust/problem-reductions/issues/183) | SR34 | secondary_discovery_only |
| `gj-discovery:P183` | [Consistency Of Database Frequency Tables](https://github.com/CodingThrust/problem-reductions/issues/183) | SR35 | secondary_discovery_only |
| `gj-discovery:P184` | [Safety Of File Protection Systems(*)](https://github.com/CodingThrust/problem-reductions/issues/183) | SR36 | secondary_discovery_only |
| `gj-discovery:P185` | [Sequencing With Release Times And Deadlines](https://github.com/CodingThrust/problem-reductions/issues/183) | SS1 | secondary_discovery_only |
| `gj-discovery:P186` | [Sequencing To Minimize Tardy Tasks](https://github.com/CodingThrust/problem-reductions/issues/183) | SS2 | secondary_discovery_only |
| `gj-discovery:P187` | [Sequencing To Minimize Tardy Task Weight](https://github.com/CodingThrust/problem-reductions/issues/183) | SS3 | secondary_discovery_only |
| `gj-discovery:P188` | [Sequencing To Minimize Weighted Completion Time](https://github.com/CodingThrust/problem-reductions/issues/183) | SS4 | secondary_discovery_only |
| `gj-discovery:P189` | [Sequencing To Minimize Weighted Tardiness](https://github.com/CodingThrust/problem-reductions/issues/183) | SS5 | secondary_discovery_only |
| `gj-discovery:P190` | [Sequencing With Deadlines And Set Up Times](https://github.com/CodingThrust/problem-reductions/issues/183) | SS6 | secondary_discovery_only |
| `gj-discovery:P191` | [Sequencing To Minimize Maximum Cumulative Cost](https://github.com/CodingThrust/problem-reductions/issues/183) | SS7 | secondary_discovery_only |
| `gj-discovery:P192` | [Multiprocessor Scheduling](https://github.com/CodingThrust/problem-reductions/issues/183) | SS8 | secondary_discovery_only |
| `gj-discovery:P193` | [Precedence Constrained Scheduling](https://github.com/CodingThrust/problem-reductions/issues/183) | SS9 | secondary_discovery_only |
| `gj-discovery:P194` | [Resource Constrained Scheduling](https://github.com/CodingThrust/problem-reductions/issues/183) | SS10 | secondary_discovery_only |
| `gj-discovery:P195` | [Scheduling With Individual Deadlines](https://github.com/CodingThrust/problem-reductions/issues/183) | SS11 | secondary_discovery_only |
| `gj-discovery:P196` | [Preemptive Scheduling](https://github.com/CodingThrust/problem-reductions/issues/183) | SS12 | secondary_discovery_only |
| `gj-discovery:P197` | [Scheduling To Minimize Weighted Completion Time](https://github.com/CodingThrust/problem-reductions/issues/183) | SS13 | secondary_discovery_only |
| `gj-discovery:P198` | [Open Shop Scheduling](https://github.com/CodingThrust/problem-reductions/issues/183) | SS14 | secondary_discovery_only |
| `gj-discovery:P199` | [Flow Shop Scheduling](https://github.com/CodingThrust/problem-reductions/issues/183) | SS15 | secondary_discovery_only |
| `gj-discovery:P200` | [No Wait Flow Shop Scheduling](https://github.com/CodingThrust/problem-reductions/issues/183) | SS16 | secondary_discovery_only |
| `gj-discovery:P201` | [Two Processor Flow Shop With Bounded Buffer](https://github.com/CodingThrust/problem-reductions/issues/183) | SS17 | secondary_discovery_only |
| `gj-discovery:P202` | [Job Shop Scheduling](https://github.com/CodingThrust/problem-reductions/issues/183) | SS18 | secondary_discovery_only |
| `gj-discovery:P203` | [Timetable Design](https://github.com/CodingThrust/problem-reductions/issues/183) | SS19 | secondary_discovery_only |
| `gj-discovery:P204` | [Staff Scheduling](https://github.com/CodingThrust/problem-reductions/issues/183) | SS20 | secondary_discovery_only |
| `gj-discovery:P205` | [Production Planning](https://github.com/CodingThrust/problem-reductions/issues/183) | SS21 | secondary_discovery_only |
| `gj-discovery:P206` | [Deadlock Avoidance](https://github.com/CodingThrust/problem-reductions/issues/183) | SS22 | secondary_discovery_only |
| `gj-discovery:P207` | [Integer Programming](https://github.com/CodingThrust/problem-reductions/issues/183) | MP1 | secondary_discovery_only |
| `gj-discovery:P208` | [Quadratic Programming(*)](https://github.com/CodingThrust/problem-reductions/issues/183) | MP2 | secondary_discovery_only |
| `gj-discovery:P209` | [Cost Parametric Linear Programming](https://github.com/CodingThrust/problem-reductions/issues/183) | MP3 | secondary_discovery_only |
| `gj-discovery:P210` | [Feasible Basis Extension](https://github.com/CodingThrust/problem-reductions/issues/183) | MP4 | secondary_discovery_only |
| `gj-discovery:P211` | [Minimum Weight Solution To Linear Equations](https://github.com/CodingThrust/problem-reductions/issues/183) | MP5 | secondary_discovery_only |
| `gj-discovery:P212` | [Open Hemisphere](https://github.com/CodingThrust/problem-reductions/issues/183) | MP6 | secondary_discovery_only |
| `gj-discovery:P213` | [KRelevancy](https://github.com/CodingThrust/problem-reductions/issues/183) | MP7 | secondary_discovery_only |
| `gj-discovery:P214` | [Traveling Salesman Polytope Non Adjacency](https://github.com/CodingThrust/problem-reductions/issues/183) | MP8 | secondary_discovery_only |
| `gj-discovery:P215` | [Knapsack](https://github.com/CodingThrust/problem-reductions/issues/183) | MP9 | secondary_discovery_only |
| `gj-discovery:P216` | [Integer Knapsack](https://github.com/CodingThrust/problem-reductions/issues/183) | MP10 | secondary_discovery_only |
| `gj-discovery:P217` | [Continuous Multiple Choice Knapsack](https://github.com/CodingThrust/problem-reductions/issues/183) | MP11 | secondary_discovery_only |
| `gj-discovery:P218` | [Partially Ordered Knapsack](https://github.com/CodingThrust/problem-reductions/issues/183) | MP12 | secondary_discovery_only |
| `gj-discovery:P219` | [Comparative Vector Inequalities](https://github.com/CodingThrust/problem-reductions/issues/183) | MP13 | secondary_discovery_only |
| `gj-discovery:P220` | [Quadratic Congruences](https://github.com/CodingThrust/problem-reductions/issues/183) | AN1 | secondary_discovery_only |
| `gj-discovery:P221` | [Simultaneous Incongruences](https://github.com/CodingThrust/problem-reductions/issues/183) | AN2 | secondary_discovery_only |
| `gj-discovery:P222` | [Simultaneous Divisibility Of Linear Polynomials](https://github.com/CodingThrust/problem-reductions/issues/183) | AN3 | secondary_discovery_only |
| `gj-discovery:P223` | [Comparative Divisibility](https://github.com/CodingThrust/problem-reductions/issues/183) | AN4 | secondary_discovery_only |
| `gj-discovery:P224` | [Exponential Expression Divisibility](https://github.com/CodingThrust/problem-reductions/issues/183) | AN5 | secondary_discovery_only |
| `gj-discovery:P225` | [Non Divisibility Of AProduct Polynomial](https://github.com/CodingThrust/problem-reductions/issues/183) | AN6 | secondary_discovery_only |
| `gj-discovery:P226` | [Non Trivial Greatest Common Divisor](https://github.com/CodingThrust/problem-reductions/issues/183) | AN7 | secondary_discovery_only |
| `gj-discovery:P227` | [Quadratic Diophantine Equations](https://github.com/CodingThrust/problem-reductions/issues/183) | AN8 | secondary_discovery_only |
| `gj-discovery:P228` | [Algebraic Equations Over Gf[2]](https://github.com/CodingThrust/problem-reductions/issues/183) | AN9 | secondary_discovery_only |
| `gj-discovery:P229` | [Root Of Modulus1](https://github.com/CodingThrust/problem-reductions/issues/183) | AN10 | secondary_discovery_only |
| `gj-discovery:P230` | [Number Of Roots For AProduct Polynomial](https://github.com/CodingThrust/problem-reductions/issues/183) | AN11 | secondary_discovery_only |
| `gj-discovery:P231` | [Periodic Solution Recurrence Relation](https://github.com/CodingThrust/problem-reductions/issues/183) | AN12 | secondary_discovery_only |
| `gj-discovery:P232` | [Permanent Evaluation](https://github.com/CodingThrust/problem-reductions/issues/183) | AN13 | secondary_discovery_only |
| `gj-discovery:P233` | [Cosine Product Integration](https://github.com/CodingThrust/problem-reductions/issues/183) | AN14 | secondary_discovery_only |
| `gj-discovery:P234` | [Equilibrium Point](https://github.com/CodingThrust/problem-reductions/issues/183) | AN15 | secondary_discovery_only |
| `gj-discovery:P235` | [Unification With Commutative Operators](https://github.com/CodingThrust/problem-reductions/issues/183) | AN16 | secondary_discovery_only |
| `gj-discovery:P236` | [Unification For Finitely Presented Algebras](https://github.com/CodingThrust/problem-reductions/issues/183) | AN17 | secondary_discovery_only |
| `gj-discovery:P237` | [Integer Expression Membership](https://github.com/CodingThrust/problem-reductions/issues/183) | AN18 | secondary_discovery_only |
| `gj-discovery:P238` | [Generalized Hex](https://github.com/CodingThrust/problem-reductions/issues/183) | GP1 | secondary_discovery_only |
| `gj-discovery:P239` | [Generalized Geography](https://github.com/CodingThrust/problem-reductions/issues/183) | GP2 | secondary_discovery_only |
| `gj-discovery:P240` | [Generalized Kayles](https://github.com/CodingThrust/problem-reductions/issues/183) | GP3 | secondary_discovery_only |
| `gj-discovery:P241` | [Sequential Truth Assignment](https://github.com/CodingThrust/problem-reductions/issues/183) | GP4 | secondary_discovery_only |
| `gj-discovery:P242` | [Variable Partition Truth Assignment](https://github.com/CodingThrust/problem-reductions/issues/183) | GP5 | secondary_discovery_only |
| `gj-discovery:P243` | [Sift](https://github.com/CodingThrust/problem-reductions/issues/183) | GP6 | secondary_discovery_only |
| `gj-discovery:P244` | [Alternating Hitting Set](https://github.com/CodingThrust/problem-reductions/issues/183) | GP7 | secondary_discovery_only |
| `gj-discovery:P245` | [Alternating Maximum Weighted Matching](https://github.com/CodingThrust/problem-reductions/issues/183) | GP8 | secondary_discovery_only |
| `gj-discovery:P246` | [Annihilation](https://github.com/CodingThrust/problem-reductions/issues/183) | GP9 | secondary_discovery_only |
| `gj-discovery:P247` | [N×n Checkers](https://github.com/CodingThrust/problem-reductions/issues/183) | GP10 | secondary_discovery_only |
| `gj-discovery:P248` | [N×n Go](https://github.com/CodingThrust/problem-reductions/issues/183) | GP11 | secondary_discovery_only |
| `gj-discovery:P249` | [Left Right Hackenbush For Redwood Furniture](https://github.com/CodingThrust/problem-reductions/issues/183) | GP12 | secondary_discovery_only |
| `gj-discovery:P250` | [Square Tiling](https://github.com/CodingThrust/problem-reductions/issues/183) | GP13 | secondary_discovery_only |
| `gj-discovery:P251` | [Crossword Puzzle Construction](https://github.com/CodingThrust/problem-reductions/issues/183) | GP14 | secondary_discovery_only |
| `gj-discovery:P252` | [Generalized Instant Insanity](https://github.com/CodingThrust/problem-reductions/issues/183) | GP15 | secondary_discovery_only |
| `gj-discovery:P253` | [Satisfiability](https://github.com/CodingThrust/problem-reductions/issues/183) | LO1 | secondary_discovery_only |
| `gj-discovery:P254` | [3Satisfiability(3sat)](https://github.com/CodingThrust/problem-reductions/issues/183) | LO2 | secondary_discovery_only |
| `gj-discovery:P255` | [Not All Equal3sat](https://github.com/CodingThrust/problem-reductions/issues/183) | LO3 | secondary_discovery_only |
| `gj-discovery:P256` | [One In Three3sat](https://github.com/CodingThrust/problem-reductions/issues/183) | LO4 | secondary_discovery_only |
| `gj-discovery:P257` | [Maximum2Satisfiability](https://github.com/CodingThrust/problem-reductions/issues/183) | LO5 | secondary_discovery_only |
| `gj-discovery:P258` | [Generalized Satisfiability](https://github.com/CodingThrust/problem-reductions/issues/183) | LO6 | secondary_discovery_only |
| `gj-discovery:P259` | [Satisfiability Of Boolean Expressions](https://github.com/CodingThrust/problem-reductions/issues/183) | LO7 | secondary_discovery_only |
| `gj-discovery:P260` | [Non Tautology](https://github.com/CodingThrust/problem-reductions/issues/183) | LO8 | secondary_discovery_only |
| `gj-discovery:P261` | [Minimum Disjunctive Normal Form](https://github.com/CodingThrust/problem-reductions/issues/183) | LO9 | secondary_discovery_only |
| `gj-discovery:P262` | [Truth Functionally Complete Connectives](https://github.com/CodingThrust/problem-reductions/issues/183) | LO10 | secondary_discovery_only |
| `gj-discovery:P263` | [Quantified Boolean Formulas(qbf)(*)](https://github.com/CodingThrust/problem-reductions/issues/183) | LO11 | secondary_discovery_only |
| `gj-discovery:P264` | [First Order Theory Of Equality(*)](https://github.com/CodingThrust/problem-reductions/issues/183) | LO12 | secondary_discovery_only |
| `gj-discovery:P265` | [Modal Logic S5Satisfiability](https://github.com/CodingThrust/problem-reductions/issues/183) | LO13 | secondary_discovery_only |
| `gj-discovery:P266` | [Modal Logic Provability(*)](https://github.com/CodingThrust/problem-reductions/issues/183) | LO14 | secondary_discovery_only |
| `gj-discovery:P267` | [Predicate Logic Without Negation](https://github.com/CodingThrust/problem-reductions/issues/183) | LO15 | secondary_discovery_only |
| `gj-discovery:P268` | [Conjunctive Satisfiability With Functions And Inequalities](https://github.com/CodingThrust/problem-reductions/issues/183) | LO16 | secondary_discovery_only |
| `gj-discovery:P269` | [Minimum Axiom Set](https://github.com/CodingThrust/problem-reductions/issues/183) | LO17 | secondary_discovery_only |
| `gj-discovery:P270` | [First Order Subsumption](https://github.com/CodingThrust/problem-reductions/issues/183) | LO18 | secondary_discovery_only |
| `gj-discovery:P271` | [Second Order Instantiation](https://github.com/CodingThrust/problem-reductions/issues/183) | LO19 | secondary_discovery_only |
| `gj-discovery:P272` | [Finite State Automaton Inequivalence](https://github.com/CodingThrust/problem-reductions/issues/183) | AL1 | secondary_discovery_only |
| `gj-discovery:P273` | [Two Way Finite State Automaton Non Emptiness](https://github.com/CodingThrust/problem-reductions/issues/183) | AL2 | secondary_discovery_only |
| `gj-discovery:P274` | [Linear Bounded Automaton Acceptance](https://github.com/CodingThrust/problem-reductions/issues/183) | AL3 | secondary_discovery_only |
| `gj-discovery:P275` | [Quasi Realtime Automaton Acceptance](https://github.com/CodingThrust/problem-reductions/issues/183) | AL4 | secondary_discovery_only |
| `gj-discovery:P276` | [Non Erasing Stack Automaton Acceptance](https://github.com/CodingThrust/problem-reductions/issues/183) | AL5 | secondary_discovery_only |
| `gj-discovery:P277` | [Finite State Automata Intersection](https://github.com/CodingThrust/problem-reductions/issues/183) | AL6 | secondary_discovery_only |
| `gj-discovery:P278` | [Reduction Of Incompletely Specified Automata](https://github.com/CodingThrust/problem-reductions/issues/183) | AL7 | secondary_discovery_only |
| `gj-discovery:P279` | [Minimum Inferred Finite State Automaton](https://github.com/CodingThrust/problem-reductions/issues/183) | AL8 | secondary_discovery_only |
| `gj-discovery:P280` | [Regular Expression Inequivalence](https://github.com/CodingThrust/problem-reductions/issues/183) | AL9 | secondary_discovery_only |
| `gj-discovery:P281` | [Minimum Inferred Regular Expression](https://github.com/CodingThrust/problem-reductions/issues/183) | AL10 | secondary_discovery_only |
| `gj-discovery:P282` | [Reynolds Covering For Context Free Grammars](https://github.com/CodingThrust/problem-reductions/issues/183) | AL11 | secondary_discovery_only |
| `gj-discovery:P283` | [Covering For Linear Grammars](https://github.com/CodingThrust/problem-reductions/issues/183) | AL12 | secondary_discovery_only |
| `gj-discovery:P284` | [Structural Inequivalence For Linear Grammars](https://github.com/CodingThrust/problem-reductions/issues/183) | AL13 | secondary_discovery_only |
| `gj-discovery:P285` | [Regular Grammar Inequivalence](https://github.com/CodingThrust/problem-reductions/issues/183) | AL14 | secondary_discovery_only |
| `gj-discovery:P286` | [Non Lr(k)Context Free Grammar](https://github.com/CodingThrust/problem-reductions/issues/183) | AL15 | secondary_discovery_only |
| `gj-discovery:P287` | [Etol Grammar Non Emptiness](https://github.com/CodingThrust/problem-reductions/issues/183) | AL16 | secondary_discovery_only |
| `gj-discovery:P288` | [Context Free Programmed Language Membership](https://github.com/CodingThrust/problem-reductions/issues/183) | AL17 | secondary_discovery_only |
| `gj-discovery:P289` | [Quasi Real Time Language Membership](https://github.com/CodingThrust/problem-reductions/issues/183) | AL18 | secondary_discovery_only |
| `gj-discovery:P290` | [Etol Language Membership](https://github.com/CodingThrust/problem-reductions/issues/183) | AL19 | secondary_discovery_only |
| `gj-discovery:P291` | [Context Sensitive Language Membership](https://github.com/CodingThrust/problem-reductions/issues/183) | AL20 | secondary_discovery_only |
| `gj-discovery:P292` | [Tree Transducer Language Membership](https://github.com/CodingThrust/problem-reductions/issues/183) | AL21 | secondary_discovery_only |
| `gj-discovery:P293` | [Register Sufficiency](https://github.com/CodingThrust/problem-reductions/issues/183) | PO1 | secondary_discovery_only |
| `gj-discovery:P294` | [Feasible Register Assignment](https://github.com/CodingThrust/problem-reductions/issues/183) | PO2 | secondary_discovery_only |
| `gj-discovery:P295` | [Register Sufficiency For Loops](https://github.com/CodingThrust/problem-reductions/issues/183) | PO3 | secondary_discovery_only |
| `gj-discovery:P296` | [Code Generation On AOne Register Machine](https://github.com/CodingThrust/problem-reductions/issues/183) | PO4 | secondary_discovery_only |
| `gj-discovery:P297` | [Code Generation With Unlimited Registers](https://github.com/CodingThrust/problem-reductions/issues/183) | PO5 | secondary_discovery_only |
| `gj-discovery:P298` | [Code Generation For Parallel Assignments](https://github.com/CodingThrust/problem-reductions/issues/183) | PO6 | secondary_discovery_only |
| `gj-discovery:P299` | [Code Generation With Address Expressions](https://github.com/CodingThrust/problem-reductions/issues/183) | PO7 | secondary_discovery_only |
| `gj-discovery:P300` | [Code Generation With Unfixed Variable Locations](https://github.com/CodingThrust/problem-reductions/issues/183) | PO8 | secondary_discovery_only |
| `gj-discovery:P301` | [Ensemble Computation](https://github.com/CodingThrust/problem-reductions/issues/183) | PO9 | secondary_discovery_only |
| `gj-discovery:P302` | [Microcode Bit Optimization](https://github.com/CodingThrust/problem-reductions/issues/183) | PO10 | secondary_discovery_only |
| `gj-discovery:P303` | [Inequivalence Of Programs With Arrays](https://github.com/CodingThrust/problem-reductions/issues/183) | PO11 | secondary_discovery_only |
| `gj-discovery:P304` | [Inequivalence Of Programs With Assignments](https://github.com/CodingThrust/problem-reductions/issues/183) | PO12 | secondary_discovery_only |
| `gj-discovery:P305` | [Inequivalence Of Finite Memory Programs(*)](https://github.com/CodingThrust/problem-reductions/issues/183) | PO13 | secondary_discovery_only |
| `gj-discovery:P306` | [Inequivalence Of Loop Programs Without Nesting](https://github.com/CodingThrust/problem-reductions/issues/183) | PO14 | secondary_discovery_only |
| `gj-discovery:P307` | [Inequivalence Of Simple Functions](https://github.com/CodingThrust/problem-reductions/issues/183) | PO15 | secondary_discovery_only |
| `gj-discovery:P308` | [Strong Inequivalence Of Ianov Schemes](https://github.com/CodingThrust/problem-reductions/issues/183) | PO16 | secondary_discovery_only |
| `gj-discovery:P309` | [Strong Inequivalence For Monadic Recursion Schemes](https://github.com/CodingThrust/problem-reductions/issues/183) | PO17 | secondary_discovery_only |
| `gj-discovery:P310` | [Non Containment For Free BSchemes](https://github.com/CodingThrust/problem-reductions/issues/183) | PO18 | secondary_discovery_only |
| `gj-discovery:P311` | [Non Freedom For Loop Free Program Schemes](https://github.com/CodingThrust/problem-reductions/issues/183) | PO19 | secondary_discovery_only |
| `gj-discovery:P312` | [Programs With Formally Recursive Procedures](https://github.com/CodingThrust/problem-reductions/issues/183) | PO20 | secondary_discovery_only |
| `gj-discovery:P313` | [Betweenness](https://github.com/CodingThrust/problem-reductions/issues/183) | MS1 | secondary_discovery_only |
| `gj-discovery:P314` | [Cyclic Ordering](https://github.com/CodingThrust/problem-reductions/issues/183) | MS2 | secondary_discovery_only |
| `gj-discovery:P315` | [Non Liveness Of Free Choice Petri Nets](https://github.com/CodingThrust/problem-reductions/issues/183) | MS3 | secondary_discovery_only |
| `gj-discovery:P316` | [Reachability For1Conservative Petri Nets(*)](https://github.com/CodingThrust/problem-reductions/issues/183) | MS4 | secondary_discovery_only |
| `gj-discovery:P317` | [Finite Function Generation(*)](https://github.com/CodingThrust/problem-reductions/issues/183) | MS5 | secondary_discovery_only |
| `gj-discovery:P318` | [Permutation Generation](https://github.com/CodingThrust/problem-reductions/issues/183) | MS6 | secondary_discovery_only |
| `gj-discovery:P319` | [Decoding Of Linear Codes](https://github.com/CodingThrust/problem-reductions/issues/183) | MS7 | secondary_discovery_only |
| `gj-discovery:P320` | [Shapley Shubik Voting Power](https://github.com/CodingThrust/problem-reductions/issues/183) | MS8 | secondary_discovery_only |
| `gj-discovery:P321` | [Clustering](https://github.com/CodingThrust/problem-reductions/issues/183) | MS9 | secondary_discovery_only |
| `gj-discovery:P322` | [Randomization Test For Matched Pairs(*)](https://github.com/CodingThrust/problem-reductions/issues/183) | MS10 | secondary_discovery_only |
| `gj-discovery:P323` | [Maximum Likelihood Ranking](https://github.com/CodingThrust/problem-reductions/issues/183) | MS11 | secondary_discovery_only |
| `gj-discovery:P324` | [Matrix Domination](https://github.com/CodingThrust/problem-reductions/issues/183) | MS12 | secondary_discovery_only |
| `gj-discovery:P325` | [Matrix Cover](https://github.com/CodingThrust/problem-reductions/issues/183) | MS13 | secondary_discovery_only |
| `gj-discovery:P326` | [Simply Deviated Disjunction](https://github.com/CodingThrust/problem-reductions/issues/183) | MS14 | secondary_discovery_only |
| `gj-discovery:P327` | [Decision Tree](https://github.com/CodingThrust/problem-reductions/issues/183) | MS15 | secondary_discovery_only |
| `gj-discovery:P328` | [Minimum Weight And/or Graph Solution](https://github.com/CodingThrust/problem-reductions/issues/183) | MS16 | secondary_discovery_only |
| `gj-discovery:P329` | [Fault Detection In Logic Circuits](https://github.com/CodingThrust/problem-reductions/issues/183) | MS17 | secondary_discovery_only |
| `gj-discovery:P330` | [Fault Detection In Directed Graphs](https://github.com/CodingThrust/problem-reductions/issues/183) | MS18 | secondary_discovery_only |
| `gj-discovery:P331` | [Fault Detection With Test Points](https://github.com/CodingThrust/problem-reductions/issues/183) | MS19 | secondary_discovery_only |
| `gj-discovery:P332` | [Graph Isomorphism](https://github.com/CodingThrust/problem-reductions/issues/183) | OPEN1 | secondary_discovery_only |
| `gj-discovery:P333` | [Subgraph Homeomorphism(for AFixed Graph H)](https://github.com/CodingThrust/problem-reductions/issues/183) | OPEN2 | secondary_discovery_only |
| `gj-discovery:P334` | [Graph Genus](https://github.com/CodingThrust/problem-reductions/issues/183) | OPEN3 | secondary_discovery_only |
| `gj-discovery:P335` | [Chordal Graph Completion](https://github.com/CodingThrust/problem-reductions/issues/183) | OPEN4 | secondary_discovery_only |
| `gj-discovery:P336` | [Chromatic Index](https://github.com/CodingThrust/problem-reductions/issues/183) | OPEN5 | secondary_discovery_only |
| `gj-discovery:P337` | [Spanning Tree Parity Problem](https://github.com/CodingThrust/problem-reductions/issues/183) | OPEN6 | secondary_discovery_only |
| `gj-discovery:P338` | [Partial Order Dimension](https://github.com/CodingThrust/problem-reductions/issues/183) | OPEN7 | secondary_discovery_only |
| `gj-discovery:P339` | [Precedence Constrained3Processor Scheduling](https://github.com/CodingThrust/problem-reductions/issues/183) | OPEN8 | secondary_discovery_only |
| `gj-discovery:P340` | [Linear Programming](https://github.com/CodingThrust/problem-reductions/issues/183) | OPEN9 | secondary_discovery_only |
| `gj-discovery:P341` | [Total Unimodularity](https://github.com/CodingThrust/problem-reductions/issues/183) | OPEN10 | secondary_discovery_only |
| `gj-discovery:P342` | [Composite Number](https://github.com/CodingThrust/problem-reductions/issues/183) | OPEN11 | secondary_discovery_only |

### Demaine-Gasarch-Hajiaghayi 2026 draft

| ID | Problem or family | Locator | Evidence status |
|---|---|---|---|
| `dgh26:bounded-occurrence-3sat` | [Bounded-occurrence 3-SAT](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 1.2.4, printed p. 49 | source_section_located_variant_audit_pending |
| `dgh26:positive-3sat` | [Positive 3-SAT (tractable control)](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 1.2.5, printed p. 52 | source_section_located_variant_audit_pending |
| `dgh26:two-colorable-perfect-matching` | [2-colorable perfect matching](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 1.3.2, printed p. 61 | source_section_located_variant_audit_pending |
| `dgh26:cryptarithms` | [Variable-base cryptarithms](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 1.3.3, printed p. 62 | source_section_located_variant_audit_pending |
| `dgh26:push-blocks` | [Pushing 1 by 1 blocks (specified puzzle variant)](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 1.3.4, printed p. 65 | source_section_located_variant_audit_pending |
| `dgh26:mario-bounded` | [Generalized Super Mario Bros. (specified variant)](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 1.3.5, printed p. 69 | source_section_located_variant_audit_pending |
| `dgh26:phutball-one-move` | [Phutball one-move win](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 1.3.6, printed p. 71 | source_section_located_variant_audit_pending |
| `dgh26:planar-3sat` | [Planar 3-SAT](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 2.3, printed p. 81 | source_section_located_variant_audit_pending |
| `dgh26:linked-planar-3sat` | [Linked planar 3-SAT](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 2.4, printed p. 82 | source_section_located_variant_audit_pending |
| `dgh26:planar-cubic-vc` | [Planar maximum-degree-3 vertex cover](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 2.5.1, printed p. 85 | source_section_located_variant_audit_pending |
| `dgh26:planar-cubic-is` | [Planar maximum-degree-3 independent set](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 2.5.1, printed p. 85 | source_section_located_variant_audit_pending |
| `dgh26:planar-ds` | [Planar dominating set](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 2.5.2, printed p. 87 | source_section_located_variant_audit_pending |
| `dgh26:planar-dhc` | [Planar directed Hamiltonian cycle](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 2.5.3, printed p. 88 | source_section_located_variant_audit_pending |
| `dgh26:shakashaka` | [Shakashaka](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 2.6.1, printed p. 90 | source_section_located_variant_audit_pending |
| `dgh26:rectilinear-monotone-planar-3sat` | [Planar rectilinear monotone 3-SAT](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 2.6.2, printed p. 91 | source_section_located_variant_audit_pending |
| `dgh26:planar-1in3` | [Planar 1-in-3-SAT](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 2.6.3, printed p. 95 | source_section_located_variant_audit_pending |
| `dgh26:planar-x3c` | [Planar X3C](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 2.6.3, printed p. 95 | source_section_located_variant_audit_pending |
| `dgh26:planar-3dm` | [Planar 3-dimensional matching](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 2.6.3, printed p. 95 | source_section_located_variant_audit_pending |
| `dgh26:positive-planar-1in3` | [Positive planar 1-in-3-SAT](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 2.6.4, printed p. 100 | source_section_located_variant_audit_pending |
| `dgh26:fixed-angle-chain` | [Flattening fixed-angle chains](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 2.6.5, printed p. 101 | source_section_located_variant_audit_pending |
| `dgh26:planar-nae3` | [Planar NAE-3-SAT (tractable boundary)](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 2.7, printed p. 102 | source_section_located_variant_audit_pending |
| `dgh26:planar-circuit-sat` | [Planar circuit SAT](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 3.3, printed p. 110 | source_section_located_variant_audit_pending |
| `dgh26:light-up` | [Light Up](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 3.4.1, printed p. 111 | source_section_located_variant_audit_pending |
| `dgh26:cubic-planar-hc` | [Maximum-degree-3 planar Hamiltonian cycle](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 4.2.1, printed p. 121 | source_section_located_variant_audit_pending |
| `dgh26:grid-hc` | [Grid graph Hamiltonian cycle](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 4.2.2, printed p. 121 | source_section_located_variant_audit_pending |
| `dgh26:cubic-grid-hc` | [Maximum-degree-3 grid graph Hamiltonian cycle](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 4.2.3, printed p. 127 | source_section_located_variant_audit_pending |
| `dgh26:catan-longest-road` | [Settlers of Catan longest road](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 4.3.1, printed p. 130 | source_section_located_variant_audit_pending |
| `dgh26:slitherlink` | [Slitherlink](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 4.3.2, printed p. 130 | source_section_located_variant_audit_pending |
| `dgh26:lawn-mowing` | [Lawn mowing and milling](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 4.3.3, printed p. 132 | source_section_located_variant_audit_pending |
| `dgh26:one-planarity` | [1-planarity](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 5.4.2, printed p. 142 | source_section_located_variant_audit_pending |
| `dgh26:disk-packing` | [Disk packing (representation audit required)](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 5.4.4, printed p. 148 | source_section_located_variant_audit_pending |
| `dgh26:edge-matching` | [Edge matching puzzle](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 5.5.1, printed p. 150 | source_section_located_variant_audit_pending |
| `dgh26:signed-edge-matching` | [Signed edge matching puzzle](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 5.5.2, printed p. 152 | source_section_located_variant_audit_pending |
| `dgh26:jigsaw` | [Generalized jigsaw](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 5.5.3, printed p. 153 | source_section_located_variant_audit_pending |
| `dgh26:polyomino-tiling` | [Polyomino tiling](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 5.5.4, printed p. 153 | source_section_located_variant_audit_pending |
| `dgh26:clickomania` | [Clickomania](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 5.6.1, printed p. 156 | source_section_located_variant_audit_pending |
| `dgh26:tetris` | [Offline Tetris (specified rule set)](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 5.6.2, printed p. 158 | source_section_located_variant_audit_pending |
| `dgh26:grid-tiling` | [Grid tiling](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 7.13.1, printed p. 192 | source_section_located_variant_audit_pending |
| `dgh26:grid-tiling-le` | [Grid tiling with inequalities](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 7.13.2, printed p. 194 | source_section_located_variant_audit_pending |
| `dgh26:unit-disk-recognition` | [Unit disk graph recognition (membership audit)](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 7.13.3, printed p. 196 | source_section_located_variant_audit_pending |
| `dgh26:perfect-codes` | [Graph perfect codes](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 7.14.3, printed p. 199 | source_section_located_variant_audit_pending |
| `dgh26:fewest-clues` | [Fewest clues (higher-class audit, outside default NP list)](https://hardness.mit.edu/drafts/2026-02-16.pdf) | section 11.7, printed p. 279 | source_section_located_variant_audit_pending |

### Curated standard problems

| ID | Problem or family | Locator | Evidence status |
|---|---|---|---|
| `standard:unary-bounded-ntm-acceptance` | [Unary-time-bounded nondeterministic Turing-machine acceptance](https://people.seas.harvard.edu/~salil/cs221/spring10/lec8.pdf) | Vadhan CS221 Lecture 8, section 3, p. 1 (equivalent bounded-witness formulation); BOUNDED_ACCEPTANCE.md | primary_reference_and_written_classification_reviewed |

<!-- END BROAD INVENTORY -->
