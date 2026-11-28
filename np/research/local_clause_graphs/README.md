# Local clause gadgets for Independent Set

The first-true selector used for the binary-table stars in RR035 also gives a smaller direct 3SAT-to-Independent Set reduction. Lean proves the scoped minima below, and Python checks the prototype. The registered S01 route uses complete satisfying tuples and has its own focused Lean proof and replay.

Keep a pair of adjacent vertices, ordered false then true, for every source variable. Normalize clauses as S01 does by removing tautologies, repeated literals, and duplicate clauses. A surviving empty clause emits the empty graph with threshold one. For each nonempty clause, create a clique of choice vertices. Each choice vertex fixes some clause literals to specified truth values. A fixed literal contributes one edge to the opposite assignment vertex. The threshold is the total number of variable and clause blocks, which forces precisely one choice from each block. There are no edges between clause blocks.

The decision variant associates a vertex to each literal and requires just that literal to be true. The exact variant also requires every earlier literal to be false. Reading the variable vertices decodes the assignment, and selecting the first true literal in each clause is the unique inverse. Cloning each first-true vertex \(c\) times in the same clique, for \(c\ge1\), gives \(c^s\) completions for each assignment when there are \(s\) surviving clauses. Clause order gives a mixed-radix tag for the copy indices. The empty-clause branch uses divisor one.

## Exact sizes and scoped lower bounds

For \(n\) declared variables and surviving nonempty clause widths \(d_1,\ldots,d_s\), the live threshold \(k'\) is \(n+s\). Its signed width is \(1+\operatorname{bitLength}(k')\), vertex IDs use \(\max(1,\operatorname{bitLength}(\max(0,N-1)))\) bits, and witnesses use \(N\) bits. The target is undirected and the threshold is inclusive.

| Variant | Vertices \(N\) | Edges \(M\) |
| --- | ---: | ---: |
| Registered S01 tuples, \(r_j=2^{d_j}-1\) | \(2n+\sum_j r_j\) | \(n+\sum_j[\binom{r_j}{2}+d_jr_j]\) |
| Decision | \(2n+\sum_j d_j\) | \(n+\sum_j[\binom{d_j}{2}+d_j]\) |
| Exact, first true | \(2n+\sum_j d_j\) | \(n+\sum_j d_j^2\) |
| Uniform local divisor \(c\) | \(2n+c\sum_j d_j\) | \(n+\sum_j[\binom{cd_j}{2}+c(d_j+\binom{d_j}{2})]\) |

The last three rows give simultaneous vertex and edge minima for the stated template when the local contract must hold on every Boolean word for the clause. The all-false word must have no surviving vertex. Any vertex that survives the singleton word with only literal \(i\) true must fix literal \(i\) to true. It cannot survive any other singleton. This gives at least \(d\) vertices and positive pins for decision, and \(cd\) of each for uniform local multiplicity \(c\).

If every choice vertex is required to specify a complete clause assignment, a vertex covers a single local word. That stricter template needs at least \(2^d-1\) vertices and \(d(2^d-1)\) edges to variable vertices even for decision. S01 attains those bounds and also gives exact witnesses. Allowing unspecified coordinates permits the smaller graphs above.

For the uniform case, consider the word with exactly \(i,j\) true. The two singleton words have \(2c\) distinct vertices between them, and at most \(c\) remain available on the two-true word. Each disappearing vertex from the \(i\)-fiber must fix \(j\) false, or vice versa. A vertex has at most one singleton anchor, so its false pin pays for at most one unordered pair. Summing gives at least \(c\binom d2\) additional edges. The clause clique contributes at least \(\binom{cd}{2}\) edges. Cloning the first-true pattern attains these bounds for all positive \(c\), with exact parsimony at \(c=1\). The argument allows extra clause vertices and arbitrary clause widths, given retained variable pairs, separate clause cliques, and the specified local fibers.

One positive ternary clause contributes \((3,6)\) vertices and edges for decision, \((3,9)\) for exact counting, and \((6,27)\) with divisor two, excluding the three variable pairs. It has seven satisfying assignments and yields twelve, seven, and fourteen independent-set witnesses respectively. The decision overcount depends on the assignment. The divisor-two version has a larger graph than the first-true exact version.

## Replay and provenance

Replay covered 760 source profiles, exhausting accepted target witnesses in 2,276 profiles. Cases included empty conjunctions and clauses, duplicate literals and clauses, tautologies, unused variables, and the conjunction of all eight signed ternary clauses. The exact graph saved vertices on 510 source profiles. The replay found 563 positive strict-factor profiles and 468 decision profiles with overcounts. An independent exhaustive cube search attained the predicted uniform minima for widths and divisors one through three.

Run `python -m np.research.local_clause_graphs.check_prefix_rows` from the workspace root. The checker caps its process at 90 MB.

The focused Lean audit checks 17 declarations, including the S01 bijection and ordinary count equality, the closed sizes in terms of surviving clause widths, and the local decision and uniform size minima. The S01 replay compares the complete graph and size fields, checks 3,484 forward and 2,020 reverse witness pairs, and exhausts 151,317 target valuations across the 760 source profiles. The cap is 1,150 MB. The smaller first-true graph's Python compiler remains a prototype. [Lean sources](../../formal/NPFormal/GraphSubset/). [Canonical verification](../../formal/verification.json).

Run `python -m np.research.local_clause_graphs.verify_lean` with the pinned canonical Lean dependencies built.

Demaine, Gasarch, and Hajiaghayi give a folklore full-tuple reduction to Clique using seven vertices per ternary clause, with direct compatibility checks between clause blocks. The retained variable pairs make the first-true graph's cross edges local to individual clause literals. RR035 already proves the corresponding CSP star selector. Priority for the graph edge bound remains open. [Computational Intractability, Theorems 1.32 and 11.15](https://hardness.mit.edu/drafts/2025-07-08.pdf). [RR035](../../RESEARCH_RESULTS.md#rr035-first-true-or-stars-minimize-labels-and-tuples).
