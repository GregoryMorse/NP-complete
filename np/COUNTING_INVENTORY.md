# Counting problem inventory

**144 explicit counting/adjacent task records.** See [CENSUS.md](CENSUS.md) for scope and [COUNTING.md](COUNTING.md) for classification and reduction rules.

C: published hard family (precise variant/reduction audit pending). M: ordinary #P membership from the stated finite polynomial verifier, no hardness claim. F: tractable control. A: adjacent task that must not be silently labeled ordinary #P.

[CSV](counting_catalog.csv) · [summary](counting_summary.json)

## Boolean

| ID | Task | Counted witnesses | Evidence |
|---|---|---|---|
| `count:001` | CNF-SAT | Full declared Boolean assignments | [C: V79E](https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/enumerate.pdf) |
| `count:002` | Width-at-most-3 SAT | Full declared Boolean assignments | [C: H21](LOCAL_SOURCES.md) |
| `count:003` | Circuit SAT | Input assignments, not gate evaluations counted separately | [C: H21](LOCAL_SOURCES.md) |
| `count:004` | 2-SAT | Full assignments satisfying binary clauses | [C: DGH26](https://hardness.mit.edu/drafts/2026-02-16.pdf) |
| `count:005` | Horn SAT | Full assignments satisfying Horn clauses | [C: CH96](https://doi.org/10.1006/inco.1996.0016) |
| `count:006` | Dual-Horn SAT | Full assignments satisfying dual-Horn clauses | [C: CH96](https://doi.org/10.1006/inco.1996.0016) |
| `count:007` | Monotone 2-CNF SAT | Full assignments of positive binary clauses | [C: CH96](https://doi.org/10.1006/inco.1996.0016) |
| `count:008` | Monotone negative 2-CNF SAT | Full assignments of negative binary clauses | [C: CH96](https://doi.org/10.1006/inco.1996.0016) |
| `count:009` | DNF satisfaction | Assignments satisfying at least one term, not term-assignment pairs | [C: CH96](https://doi.org/10.1006/inco.1996.0016) |
| `count:010` | 1-in-3 SAT | Full assignments satisfying exact-one signed triples | [C: CH96](https://doi.org/10.1006/inco.1996.0016) |
| `count:011` | Positive 1-in-3 SAT | Full assignments satisfying exact-one positive triples | [C: CH96](https://doi.org/10.1006/inco.1996.0016) |
| `count:012` | NAE-3-SAT | Labeled full assignments; complement pairs retained | [C: CH96](https://doi.org/10.1006/inco.1996.0016) |
| `count:013` | Positive NAE-3-SAT | Full two-colorings of indexed hypergraph vertices | [C: CH96](https://doi.org/10.1006/inco.1996.0016) |
| `count:014` | Boolean CSP with fixed non-affine language | Assignments; exact language and constants must be fixed | [C: CH96](https://doi.org/10.1006/inco.1996.0016) |
| `count:015` | Finite-domain CSP with fixed language | Assignments to all declared variables | [M: DR13](https://arxiv.org/abs/1003.3879) |
| `count:016` | Boolean affine CSP | Assignments satisfying an affine system | [F: CH96](https://doi.org/10.1006/inco.1996.0016) |
| `count:017` | XOR-SAT | Assignments satisfying GF(2) linear equations | [F: H21](LOCAL_SOURCES.md) |
| `count:018` | Bounded-occurrence CNF models | Full assignments; occurrence bound specified per subnode | [M: DGH26](https://hardness.mit.edu/drafts/2026-02-16.pdf) |
| `count:019` | Planar 3-SAT models | Full assignments; exact planar incidence convention | [M: DGH26](https://hardness.mit.edu/drafts/2026-02-16.pdf) |
| `count:020` | CNF models of exact Hamming weight k | Full assignments with exactly k true variables | [M: H21](LOCAL_SOURCES.md) |
| `count:021` | CNF models of weight at most k | Full assignments with bounded true-variable count | [M: H21](LOCAL_SOURCES.md) |
| `count:022` | SAT with fixed input assumptions | Full assignments extending the assumptions | [M: H21](LOCAL_SOURCES.md) |
| `count:023` | CNF+XOR models | Full assignments satisfying clauses and XOR equations | [M: H21](LOCAL_SOURCES.md) |
| `count:024` | Models above a MaxSAT threshold | Assignments satisfying at least k clauses | [M: LOCAL](DESIGN.md) |
| `count:025` | Models below a weighted soft-clause budget | Full assignments meeting hard clauses and cost bound | [M: LOCAL](DESIGN.md) |
| `count:026` | SAT models on bounded treewidth input | Full assignments; decomposition and encoding explicit | [M: H21](LOCAL_SOURCES.md) |

## Graph

| ID | Task | Counted witnesses | Evidence |
|---|---|---|---|
| `count:027` | Independent sets | All vertex subsets inducing no edge, including empty | [C: DG00](https://pages.cs.wisc.edu/~jyc/880/Dyer-Greenhill.pdf) |
| `count:028` | Bipartite independent sets (exact #BIS) | Independent subsets in an input bipartite graph | [C: PB83](https://doi.org/10.1137/0212053) |
| `count:029` | Exactly-k independent sets | Independent vertex subsets of size k, k in input | [M: LOCAL](DESIGN.md) |
| `count:030` | Maximal independent sets | Inclusion-maximal independent vertex subsets | [M: LOCAL](DESIGN.md) |
| `count:031` | Cliques | All clique vertex subsets; size-zero convention explicit | [M: LOCAL](DESIGN.md) |
| `count:032` | Exactly-k cliques | Clique vertex subsets of size k, k in input | [M: LOCAL](DESIGN.md) |
| `count:033` | Maximal cliques | Inclusion-maximal clique vertex subsets | [M: LOCAL](DESIGN.md) |
| `count:034` | Vertex covers | All covering vertex subsets | [C: PB83](https://doi.org/10.1137/0212053) |
| `count:035` | Bipartite vertex covers | All covering vertex subsets of bipartite graph | [C: PB83](https://doi.org/10.1137/0212053) |
| `count:036` | Vertex covers of size at most k | All qualifying vertex subsets | [M: LOCAL](DESIGN.md) |
| `count:037` | Minimal vertex covers | Inclusion-minimal covering vertex subsets | [M: LOCAL](DESIGN.md) |
| `count:038` | Dominating sets | All dominating vertex subsets | [M: LOCAL](DESIGN.md) |
| `count:039` | Dominating sets of size at most k | Qualifying closed-neighborhood dominating subsets | [M: LOCAL](DESIGN.md) |
| `count:040` | Minimal dominating sets | Inclusion-minimal dominating subsets | [M: LOCAL](DESIGN.md) |
| `count:041` | Independent dominating sets | Vertex subsets satisfying both properties | [M: LOCAL](DESIGN.md) |
| `count:042` | Total dominating sets | Vertex subsets dominating every vertex by a neighbor | [M: LOCAL](DESIGN.md) |
| `count:043` | Proper labeled 3-colorings | Maps into three fixed color labels | [C: DG00](https://pages.cs.wisc.edu/~jyc/880/Dyer-Greenhill.pdf) |
| `count:044` | Proper labeled q-colorings, fixed q at least 3 | Maps into fixed q labels | [C: DG00](https://pages.cs.wisc.edu/~jyc/880/Dyer-Greenhill.pdf) |
| `count:045` | Proper labeled 2-colorings | Maps into two labels; zero or 2 to component count | [F: DG00](https://pages.cs.wisc.edu/~jyc/880/Dyer-Greenhill.pdf) |
| `count:046` | List colorings | Maps respecting explicit lists and edge inequalities | [M: LOCAL](DESIGN.md) |
| `count:047` | Precoloring extensions | Full colorings extending fixed colors | [M: LOCAL](DESIGN.md) |
| `count:048` | Graph homomorphisms to fixed H | All adjacency-preserving vertex maps | [M: DG00](https://pages.cs.wisc.edu/~jyc/880/Dyer-Greenhill.pdf) |
| `count:049` | Graph homomorphisms, G and H in input | All adjacency-preserving vertex maps | [M: DG00](https://pages.cs.wisc.edu/~jyc/880/Dyer-Greenhill.pdf) |
| `count:050` | Graph embeddings | Injective adjacency-preserving maps, not images modulo automorphisms | [M: LOCAL](DESIGN.md) |
| `count:051` | Induced graph embeddings | Injective maps preserving edges and nonedges | [M: LOCAL](DESIGN.md) |
| `count:052` | Perfect bipartite matchings / 0-1 permanent | Matching edge sets, equivalently accepting permutations | [C: V79P](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/Valiant_permanent.pdf) |
| `count:053` | Perfect matchings in general graphs | Perfect matching edge sets | [C: V79E](https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/enumerate.pdf) |
| `count:054` | All matchings | Matching edge subsets of arbitrary cardinality | [C: V79E](https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/enumerate.pdf) |
| `count:055` | Bipartite all matchings | Matching edge subsets in bipartite graph | [C: V79E](https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/enumerate.pdf) |
| `count:056` | Exactly-k matchings | Matching edge subsets of size k, k in input | [M: LOCAL](DESIGN.md) |
| `count:057` | Maximal bipartite matchings | Inclusion-maximal matching edge sets | [C: DGH26](https://hardness.mit.edu/drafts/2026-02-16.pdf) |
| `count:058` | Cycle covers | Directed permutation edge sets visiting every vertex once | [M: V79P](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/Valiant_permanent.pdf) |
| `count:059` | Directed Hamiltonian cycles | Directed cyclic orders modulo rotation | [C: V79E](https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/enumerate.pdf) |
| `count:060` | Undirected Hamiltonian cycles | Spanning cycle edge sets, modulo reversal | [C: H21](LOCAL_SOURCES.md) |
| `count:061` | Directed Hamiltonian paths | Ordered spanning vertex permutations | [M: LOCAL](DESIGN.md) |
| `count:062` | Endpoint-constrained directed Hamiltonian paths | Spanning paths from specified s to t | [M: LOCAL](DESIGN.md) |
| `count:063` | Undirected Hamiltonian paths | Spanning paths in canonical orientation | [M: LOCAL](DESIGN.md) |
| `count:064` | Simple s-t paths | Ordered simple paths with fixed endpoints | [C: V79E](https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/enumerate.pdf) |
| `count:065` | Simple cycles | Canonical simple cycle edge sets; lengths at least 3 undirected | [M: LOCAL](DESIGN.md) |
| `count:066` | Acyclic orientations | Edge orientations inducing no directed cycle | [M: JVW90](https://doi.org/10.1017/S0305004100068936) |
| `count:067` | Eulerian orientations | Edge orientations with balanced indegree/outdegree at every vertex | [C: EO08](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/EJC/Volume_15/PDF/v15i1r77.pdf) |
| `count:068` | Planar Eulerian orientations | Eulerian orientations in planar input graphs | [C: EO08](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/EJC/Volume_15/PDF/v15i1r77.pdf) |
| `count:069` | Alpha-orientations | Edge orientations with specified outdegree vector | [M: EO08](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/EJC/Volume_15/PDF/v15i1r77.pdf) |
| `count:070` | Undirected Euler tours | Canonical edge-ID tours; start and reversal conventions explicit | [M: LOCAL](DESIGN.md) |
| `count:071` | Directed Euler tours | Canonical tours with a fixed root/start convention | [F: LOCAL](DESIGN.md) |
| `count:072` | All spanning trees | Spanning tree edge sets | [F: LOCAL](DESIGN.md) |
| `count:073` | Spanning forests | Acyclic spanning edge subsets | [M: JVW90](https://doi.org/10.1017/S0305004100068936) |
| `count:074` | Spanning connected subgraphs | Edge subsets retaining connectivity | [C: PB83](https://doi.org/10.1137/0212053) |
| `count:075` | s-t connected subgraphs | Edge subsets preserving s-t reachability | [C: V79E](https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/enumerate.pdf) |
| `count:076` | All-terminal reliability numerator at probability one half | Successful edge subsets, not rational probability | [C: PB83](https://doi.org/10.1137/0212053) |
| `count:077` | Two-terminal reliability numerator at probability one half | Edge subsets connecting designated terminals | [C: V79E](https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/enumerate.pdf) |
| `count:078` | Minimum-cardinality s-t cuts | Cut edge sets verified against polynomial min-cut value | [C: PB83](https://doi.org/10.1137/0212053) |
| `count:079` | Cuts above a size threshold | Canonical unordered bipartitions meeting cut bound | [M: LOCAL](DESIGN.md) |
| `count:080` | Balanced cuts below a size threshold | Canonical equal-size bipartitions meeting cut bound | [M: LOCAL](DESIGN.md) |
| `count:081` | Directed feedback vertex deletions of size at most k | Deletion subsets leaving a DAG | [M: LOCAL](DESIGN.md) |
| `count:082` | Feedback vertex deletions of size at most k | Deletion subsets leaving an undirected forest | [M: LOCAL](DESIGN.md) |
| `count:083` | Directed feedback arc deletions of size at most k | Deletion arc subsets leaving a DAG | [M: LOCAL](DESIGN.md) |
| `count:084` | Odd-cycle transversals of size at most k | Deletion vertex subsets leaving a bipartite graph | [M: LOCAL](DESIGN.md) |
| `count:085` | Steiner trees below a budget | Tree edge sets spanning terminals, no redundant connected supersets | [M: LOCAL](DESIGN.md) |
| `count:086` | TSP tours below a budget | Canonical tours satisfying total cost bound | [M: LOCAL](DESIGN.md) |
| `count:087` | Edge colorings | Maps from edges into fixed labeled colors | [M: LOCAL](DESIGN.md) |

## Sets

| ID | Task | Counted witnesses | Evidence |
|---|---|---|---|
| `count:088` | Exact covers | Indexed subfamilies covering each element exactly once | [M: H21](LOCAL_SOURCES.md) |
| `count:089` | Exact covers by triples | Indexed triple subfamilies exactly covering universe | [M: DGH26](https://hardness.mit.edu/drafts/2026-02-16.pdf) |
| `count:090` | Set covers of size at most k | Indexed covering subfamilies meeting size bound | [M: LOCAL](DESIGN.md) |
| `count:091` | Hitting sets of size at most k | Universe subsets meeting every constraint set | [M: LOCAL](DESIGN.md) |
| `count:092` | Set packings of size exactly k | Indexed disjoint subfamilies | [M: LOCAL](DESIGN.md) |
| `count:093` | 3-dimensional perfect matchings | Triple subsets covering all three parts exactly | [M: LOCAL](DESIGN.md) |
| `count:094` | 3-dimensional matchings of size k | Triple subsets with no repeated coordinate | [M: LOCAL](DESIGN.md) |
| `count:095` | Hypergraph proper two-colorings | Full labeled vertex colorings with nonmonochromatic edges | [M: CH96](https://doi.org/10.1006/inco.1996.0016) |
| `count:096` | Set partitions with bounded block sizes | Canonical unordered partitions, not labeled bins | [M: LOCAL](DESIGN.md) |
| `count:097` | Exact intersections / exact hitting sets | Universe subsets meeting each listed set exactly once | [M: LOCAL](DESIGN.md) |

## Numeric

| ID | Task | Counted witnesses | Evidence |
|---|---|---|---|
| `count:098` | Subset-sum solutions | Subsets of indexed integers with sum exactly T | [M: CSES](https://cses.fi/problemset/task/1628/) |
| `count:099` | Knapsack-feasible subsets | Indexed subsets with total weight at most W | [M: LOCAL](DESIGN.md) |
| `count:100` | Weight-and-profit knapsack witnesses | Indexed subsets meeting both capacity and profit bound | [M: LOCAL](DESIGN.md) |
| `count:101` | Equal partitions | Unordered complementary item subsets of equal sum | [M: LOCAL](DESIGN.md) |
| `count:102` | 3-partitions | Canonical partitions into triples of equal sum | [M: LOCAL](DESIGN.md) |
| `count:103` | Binary ILP solutions | Boolean vectors satisfying explicit inequalities | [M: LOCAL](DESIGN.md) |
| `count:104` | Pseudo-Boolean solutions | Boolean vectors satisfying exact integer constraints | [M: H21](LOCAL_SOURCES.md) |
| `count:105` | QUBO threshold solutions | Boolean vectors meeting a quadratic cost threshold | [M: LOCAL](DESIGN.md) |
| `count:106` | Nonnegative integer contingency tables | Tables with prescribed margins; entries bounded by margins | [M: LOCAL](DESIGN.md) |
| `count:107` | 0-1 matrices with prescribed margins | Binary matrices with given row and column sums | [M: LOCAL](DESIGN.md) |
| `count:108` | Linear-code words of weight k | Distinct codeword vectors, not generator preimages | [M: LOCAL](DESIGN.md) |
| `count:109` | Syndrome errors of weight at most k | Binary vectors e with He=s and bounded weight | [M: LOCAL](DESIGN.md) |

## Order

| ID | Task | Counted witnesses | Evidence |
|---|---|---|---|
| `count:110` | Linear extensions | Topological permutations of a poset | [C: BW91](https://doi.org/10.1145/103418.103441) |
| `count:111` | Antichains | Pairwise-incomparable subsets of a poset | [C: PB83](https://doi.org/10.1137/0212053) |
| `count:112` | Order ideals | Downward-closed subsets of a poset | [M: PB83](https://doi.org/10.1137/0212053) |
| `count:113` | Topological orders of a DAG | Full vertex permutations respecting arcs | [C: BW91](https://doi.org/10.1145/103418.103441) |
| `count:114` | Precedence-feasible schedules of bounded makespan | Integral bounded start vectors with canonical machine semantics | [M: LOCAL](DESIGN.md) |
| `count:115` | Machine assignments below a makespan bound | Assignments to labeled machines, canonical no-idle schedule rule | [M: LOCAL](DESIGN.md) |
| `count:116` | Job orders below a tardiness bound | Permutations of indexed jobs | [M: LOCAL](DESIGN.md) |

## Strings

| ID | Task | Counted witnesses | Evidence |
|---|---|---|---|
| `count:117` | Accepted words of length L in a DFA | Words, L unary or explicitly bounded | [F: LOCAL](DESIGN.md) |
| `count:118` | Accepted words of length L in an NFA | Distinct words, not nondeterministic accepting runs | [M: LOCAL](DESIGN.md) |
| `count:119` | Length-L paths in an explicit automaton | State/transition sequences; integer matrix-power DP | [F: LOCAL](DESIGN.md) |
| `count:120` | Common subsequences of fixed length | Distinct strings embedded in all input strings | [M: LOCAL](DESIGN.md) |
| `count:121` | Common superstrings of bounded length | Distinct strings over an explicit alphabet | [M: LOCAL](DESIGN.md) |
| `count:122` | Closest strings | Strings within a Hamming radius of every input string | [M: LOCAL](DESIGN.md) |

## Puzzles

| ID | Task | Counted witnesses | Evidence |
|---|---|---|---|
| `count:123` | Generalized Sudoku completions | Full symbol grids, variable block size | [M: H21](LOCAL_SOURCES.md) |
| `count:124` | Latin-square completions | Completed labeled grids | [M: H21](LOCAL_SOURCES.md) |
| `count:125` | Nonogram completions | Binary grids satisfying row and column clues | [M: LOCAL](DESIGN.md) |
| `count:126` | Minesweeper consistent placements | Mine subsets satisfying all input clues | [M: H21](LOCAL_SOURCES.md) |
| `count:127` | Finite-board domino tilings | Tile-placement sets, not placement order | [M: LOCAL](DESIGN.md) |
| `count:128` | Planar domino tilings | Perfect matchings of the planar cell-adjacency graph | [F: LOCAL](DESIGN.md) |
| `count:129` | Bounded-region polyomino tilings | Canonical tile placements in explicitly represented area | [M: DGH26](https://hardness.mit.edu/drafts/2026-02-16.pdf) |
| `count:130` | Slitherlink solutions | Cycle edge sets satisfying clues | [M: DGH26](https://hardness.mit.edu/drafts/2026-02-16.pdf) |
| `count:131` | Light Up solutions | Bulb-placement subsets satisfying illumination clues | [M: DGH26](https://hardness.mit.edu/drafts/2026-02-16.pdf) |
| `count:132` | Bounded-length classical plans | Action sequences of exactly T with explicit termination padding | [M: LOCAL](DESIGN.md) |

## Voting

| ID | Task | Counted witnesses | Evidence |
|---|---|---|---|
| `count:133` | Raw Banzhaf swings | Coalitions in which a given voter is pivotal | [C: POWER09](https://doi.org/10.1016/j.tcs.2008.09.034) |
| `count:134` | Raw Shapley-Shubik pivotal permutations | Permutations in which the designated voter is pivotal | [C: POWER09](https://doi.org/10.1016/j.tcs.2008.09.034) |
| `count:135` | Winning coalitions | Subsets meeting the weighted voting quota | [M: LOCAL](DESIGN.md) |
| `count:136` | Successful plurality voter-deletion subsets | Indexed voter subsets of size at most k whose deletion makes p a winner, fixed tie rule | [M: LOCAL](DESIGN.md) |

## Adjacent

| ID | Task | Counted witnesses | Evidence |
|---|---|---|---|
| `count:137` | Projected model counting | Distinct projected assignments with existential completion | [A: MC26](https://mccompetition.org/2026/mc_description) |
| `count:138` | Rational weighted model counting | Weighted sum of full assignments, not necessarily an integer | [A: MC26](https://mccompetition.org/2026/mc_description) |
| `count:139` | Complex-weighted Holant or CSP | Signature partition sums may be signed or complex | [A: DR13](https://arxiv.org/abs/1003.3879) |
| `count:140` | Signed integer permanent | Signed weighted permutation sum, not ordinary #P automatically | [A: V79P](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/Valiant_permanent.pdf) |
| `count:141` | Tutte polynomial at arbitrary algebraic points | May be signed or complex; classify evaluation point | [A: JVW90](https://doi.org/10.1017/S0305004100068936) |
| `count:142` | Normalized voting power index | Rational normalization of raw counts | [A: POWER09](https://doi.org/10.1016/j.tcs.2008.09.034) |
| `count:143` | Counts of optimal witnesses | Optimality usually lacks a polynomial verifier unless optimum is supplied/certified | [A: LOCAL](DESIGN.md) |
| `count:144` | Probability of a database query | Rational weighted world count; query/data complexity and encoding explicit | [A: LOCAL](DESIGN.md) |

