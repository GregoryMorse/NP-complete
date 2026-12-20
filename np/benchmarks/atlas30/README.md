# Atlas 3.0 experiments | Width and four retired UNSAT cases

The [native elimination solver](../../native_sat/width.cpp) and
[Python reference](../../native_sat/bucket.py) are independent implementations.
The first experiment measures the effect of the order on a general SAT algorithm.
The four competition cases below use separate structural methods. All inputs in
this report are constructed or previously inspected. The [2.7 held-out
scores](../atlas29/RESULTS.md) stand unchanged.

## Four verified refutations

Each row gives the median of three single-process Linux runs of the final frontend
with an eight-second discovery and completion budget, no CDCL backend, and a
separate checker. Times include process startup. All twelve results passed
`lrat-check`. Proof bytes for each input were identical in every repetition,
including three earlier runs before hardening the width solver.

| Retired input | Variables | Clauses | Method | Solve ms | Check ms | Additions | Bytes |
|---|---:|---:|---|---:|---:|---:|---:|
| Tseitin ff5170c6 | 114 | 888 | Wider XOR tables | 4.72 | 11.39 | 5,148 | 224,504 |
| Relativized pigeonhole 189e5991 | 800 | 7,850 | Two-stage Hall | 70.21 | 472.16 | 516,745 | 24,582,658 |
| Graph isomorphism 0a11a3dc | 47,888 | 12,696,716 | Sparse support and projected parity | 3,880.60 | 3,707.93 | 38,938 | 16,976,896 |
| FPGA routing b400f236 | 3,771 | 270,136 | Binary choices in a conflict clique | 155.43 | 182.25 | 2,455 | 120,820 |

[Final traces and checksums](verified.json) record timings and proof digests.
[Preliminary measurements](retired.json) use a different binary. The original
[locked input list](../atlas29/inputs0.json) supplies both file digests.
The two deletion-free Hall proofs also passed the [independent strict
replayer](../atlas25/strict.py). It classified 144,478 RUP, 228,627
non-vacuous RAT and 143,640 pure-pivot additions on the square, and
835, 882 and 738 respectively on routing. Proof files can be regenerated
from the pinned CNFs. Only the records are checked in.

The [frozen 2.7 frontend](baseline.json) returned UNKNOWN on all four even
with 12.5 seconds available. FPGA routing had already been solved by Kissat
and AE in the previous evaluation. All seven arms had missed the other three.
This is a post-score comparison. An eight-second allowance on every miss
would have a substantial opportunity cost. The controller still defaults
to 100 ms before fallback, with a separate planning extension. In particular
the routing and GI runs above cannot be assumed to fit that default.

### What changed

* **Tseitin.** Four complete seven-variable XOR relations were outside the
  previous six-variable index. The [collector](../../native_sat/tables.cpp)
  now tracks up to 8,192 distinct additional scopes of width seven or eight
  by premise ID. It checks each required sign pattern before using an equation.
  The existing 64-bit masks remain confined to width six and below.
* **Relativized pigeonhole.** The short symmetry screen hit its cap. With a
  longer window [both rewrites](symmetry.json) succeeded, taking 145 and
  190 swaps, but neither backend run finished within 15 seconds. This does
  not settle their behavior at 60 seconds. A direct [activation
  proof](../../native_sat/dense_hall.cpp) avoids that search.
* **GI.** The raw graph has 484 choice clauses and 12,696,232 binary
  exclusions. The old 12-million sparse edge limit truncated extraction,
  even with four seconds available. Raising the sparse limit to 16 million
  let the support pass hand 11 projected equations to the parity compiler.
  This change also permits higher memory use. No new GI complexity bound
  follows.
* **Routing.** All 270,136 clauses have width six. Grouping by incidence
  and counting clauses per variable scope proposes a graph on three-bit
  choices. A bounded greedy search found nine pairwise conflicting choices
  for eight values. The [decoder](../../native_sat/binary_hall.cpp)
  checks bit alignment and all 288 forbidden pairs from the actual clauses.
  Counts alone cannot justify a conflict. The sparse search considers
  uniform direct encodings of two through six bits, at most 4,096 eligible
  groups and eight candidate cliques. Failure simply leaves the input
  for the other engines.

### The two-stage Hall certificate

Let each of k rows require at least one of k columns. Choices in a column
are mutually exclusive across rows. Every choice in column j implies its
activation literal R_j. If R_j is false, each demand loses that column.
For each row, the demand and the implication give one RUP clause containing
R_j and the other k-1 choices. Under the guard we now have k demands for
k-1 slots. The guarded Hall refutation derives R_j. Repeat for every j.

Each forced R_j opens a second demand for one of k-1 final slots. The
corresponding pairs of activation units reduce guarded four-literal
exclusions to binary mutexes. One final Hall refutation closes the proof.
Neither layer requires within-row uniqueness. The recognizer checks the
signed premise IDs, a disjoint square and a common slot alignment before
writing any additions. It currently handles 5 through 24 columns subject
to the input and clause filters.

For H(d) = (11d³ − 6d² − 2d)/3 additions in the existing dense Hall compiler,
the exact total for this schedule is

    (k+1) H(k−1) + k² + k + (k−1) binom(k,2).

At k=20 this is 21 × 24,415 + 400 + 20 + 3,610 = 516,745.
The [Lean module](../../formal/NPFormal/BucketElimination.lean) proves both
logical stages from the rectangle lemma and checks the numerical identity.
This is a cost for a specific construction. No minimality is claimed.

## Certified bucket elimination

The primal graph joins two variables when they share a clause. The
incidence graph has one vertex per variable and one per clause, with
edges for occurrences. This distinction matters, especially when clauses
can be wide. See [Samer and Szeider on CNF graph parameters](https://www.ac.tuwien.ac.at/files/pub/SamerSzeider10.pdf).
The algorithm is Boolean variable elimination, with a reason ID attached
to every impossible separator valuation.

Given an order, complete the remaining neighborhood S of the next
variable x to a clique, then remove x. Let d be the size of S. Route each
clause to its earliest variable. The factor produced by a bucket goes
to the earliest member of S, if any. Clique fill ensures that every
factor received at x has scope contained in {x} ∪ S. In particular,
its scope contains x. The input may be disconnected.

For each assignment a of S, try x = 0 and x = 1. A bit is impossible
exactly when an input clause or a received factor excludes it.

* If either bit works, store one working bit, preferring zero. Visit the
  buckets in reverse order to recover a total assignment. Recheck the
  original CNF including unused variables and tautologies.
* If both fail, store the clause forbidding a. Under its negation the
  first reason is unit on x and the second conflicts. These two ordered
  hints suffice even if a reason has smaller scope. A repeated pivot may
  first need a one-hint normalization clause, obtained by falsifying the
  whole original clause. A blocked empty separator proves UNSAT. The
  native writer walks backward from that clause and emits only needed
  ancestors, renumbering their hints. An empty input clause is a
  separate one-hint case.

The local projection is existential quantification. All factors not
mentioning x remain untouched. Induction therefore gives the exact
residual predicate after every prefix. The Lean module proves elimination,
exclusion, forward preservation, reverse model restoration and
equisatisfiability for an arbitrary sequence of stages satisfying that
projection contract. It does not verify the C++ tables, the planner,
DIMACS parsing, LRAT serialization or the separator theorem.

With induced width w the number of cells is C = Σ 2^d ≤ n 2^w.
On simple inputs there are at most C bucket additions of width at most w,
each with two hints. Allow up to m normalization clauses of width at most
w+1 for repeated literals, plus the empty-input shortcut. Parent scopes
are projected by scanning at most w positions per child and valuation.
The core table work is O((m+n)(w+1)2^w) plus input reading, polynomial
order construction and certificate serialization. Storage is polynomial
in the input and C. Width is the measured width of this order. Finding
minimum treewidth is outside this claim.

### Why the planner gives a planar bound

[separators.py](../../native_sat/separators.py) implements a constructive,
polynomial-time variant of planar nested dissection. The [Lipton–Tarjan
theorem](https://epubs.siam.org/doi/10.1137/0136016) and [Erickson's
tree–cotree exposition](https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/14-planar-separators.html)
give background. The following argument explains the specific search
used here.

1. For a connected block of size N, take a BFS level at the median
   vertex. Use the closest levels on either side of the median, inclusive,
   of size at most L = ⌈√N⌉. Level zero and a final empty level guarantee
   endpoints. The two rims have at most 2L vertices. Each exterior part
   has size at most N/2. Strictly intermediate levels all have more than
   L vertices, so there are fewer than L of them. BFS edges cannot skip
   over a removed level.
2. If the middle still has a component larger than N/2, contract the
   lower BFS ball to a root and discard the upper rim and everything
   beyond it. For planar input this is planar. Suppress loops and
   duplicate edges, retaining one parent edge per vertex. The original
   BFS parents give a spanning tree of height at most L. Augment to a
   plane triangulation without adding vertices, retaining this tree.
   The case of at most two vertices is immediate.
3. Give each middle vertex unit weight on any incident face. The dual
   edges of non-tree edges form a tree. Take a weighted centroid face
   in that tree, so each branch has at most half the total weight.
   Removing the paths from the root to the three corners separates those
   branches. Indeed, each incident dual tree edge corresponds to a
   fundamental cycle contained in the path union. Its two sides separate
   that branch from the remaining dual tree. A surviving connected
   component cannot cross such a cycle and none of its vertices lie on
   the centroid face. Its weight is at most that of one branch.
4. The code only needs the existence argument. It tries up to three
   path endpoints and tests balance on the actual middle graph. The
   contracted root is already behind the removed rim. No embedding or
   triangulation is trusted. The two rims and at most three paths cost
   at most 5L vertices. Exhaustive endpoint enumeration may be expensive
   but is polynomial. The search can fail on a nonplanar graph.
5. In incidence mode also remove every variable of each cut clause
   still in this block. This multiplies the boundary size by at most
   max(1,k) for maximum clause arity k. No primal edge connects distinct
   child interiors. Recurse on those interiors before emitting the
   boundary variables. A fill edge represents a path whose internal
   vertices were already eliminated, so it cannot pass a live ancestor
   boundary into a sibling. A vertex's later neighbors are thus bounded
   by the sum of boundary sizes on its recursion path. Since block sizes
   at least halve, the sum is O(√N) for primal dissection and O(k√N)
   for incidence dissection.

Consequently the **uncapped** algorithm takes polynomial input factors
times 2^O(√n) for a planar primal graph, or 2^O(k√(n+m)) for a planar
incidence graph. For fixed k the latter is subexponential in total graph
size. Any supplied order of logarithmic width also gives polynomial time.
A planar source instance alone gives no such guarantee about an arbitrary
encoding. There is no general SAT exponent claim, assumption about CDCL
lower bounds, or inference about ETH from timing samples.

### Native limits and order choice

`--width=W` explicitly selects elimination alone, independent of all
structural detectors and CDCL. The input must fit the normal resident
arena. Other checks include W from 0 to 20, 50,000 variables, 200,000
clauses, one million initial edges, four million cells, and a 200-million
scan estimate. A resource refusal returns UNKNOWN with no proof. A bad
order on a loaded input is an error. The parser requires every positive
DIMACS variable exactly once, including unused variables. Native fill is
recomputed and ignores tautologies. The planner may overestimate width
by retaining tautologies.

Without an order, the native program takes minimum current degree, breaking
ties by variable ID. The planner's `--best-of` compares the separator and
minimum-degree orders by width, then cells, keeping the planar guarantee.
The Python reference uses natural order if no separator is found. Its
unbounded tables are for small examples or known narrow orders. Do not
run it on wide unchecked instances.

## Validation

[exercise.py](exercise.py) and [the final counts](exercise.json) cover
995 native calls. These were separate from all archived competition
cases. Every SAT model was checked against its input. Of 509 UNSAT calls,
371 passed the pinned external checker and 138 were replayed only by the
strict Python checker. In total 493 proofs passed strict replay, with
overlap. The external checker first rejected duplicate pivots as non-unit.
After fixing normalization, it aborted on a tiny repeated-literal input
with two opposite repeated units. For the final suite, inputs containing
repeated variables within a clause, including tautologies, went directly
to strict replay. The suite also checks the exact one-hint output on
empty premises. No unchecked refutation was credited.

* Two orders on each of 443 formulas gave 886 agreements with exhaustive
  truth tables. The set includes all 256 subsets of the eight distinct
  unit and binary clauses on two variables, the full eight-clause
  three-variable contradiction, zero variables, empty CNFs and clauses,
  disconnected graphs, repeats, and 180 seeded random formulas.
* Eight invalid argument or order cases failed as intended. Three
  budget cases declined cleanly. Two width-zero cases checked opposite
  units and a discarded tautology.
* Thirty-four structural controls included signed permutations,
  deleted constraints and same-size replacements by duplicates.
  All twelve positive controls verified and all 22 damaged controls
  produced no refutation.
* The remaining 62 runs compare orders on satisfiable and unsatisfiable
  planar examples. The simple grid uses adjacent inequalities and
  triangular clauses. At side 10 the degree order used 137,463 cells
  versus 1,088,423 for primal dissection.

The second series uses genuine three-literal clauses. Close each pair of
corner vertices along its outer row and split each degree-four vertex
into two degree-three vertices preserving cyclic order. Each edge has
one variable. Encode one parity constraint per vertex with four clauses.
Assign charges from a known edge assignment, then flip one charge for
the negative case. Summing the equations cancels every edge twice.
This is a planar primal graph because one can replace each degree-three
vertex by a triangle and contract the connecting edges. Repeated clause
scopes need not yield planar incidence graphs. The width solver saw only
clauses and used no parity shortcut.

| Side | Variables | Degree width | Degree cells | UNSAT RUP steps | Primal nested cells | Incidence nested cells |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 15 | 5 | 215 | 123 | 639 | 335 |
| 4 | 30 | 5 | 559 | 287 | 11,343 | 7,279 |
| 5 | 51 | 8 | 2,991 | 1,623 | 569,199 | 90,607 |
| 6 | 78 | 9 | 7,359 | 3,935 | cap | 721,455 |
| 7 | 111 | 12 | 26,895 | 14,471 | cap | cap |

RUP steps are for the degree order. Each cap occurred in both polarities,
with zero proof output. Offline tests independently recompute filled
widths and check the order selector. These small structured runs test
correctness and sensitivity to the order. They do not measure an
asymptotic exponent or establish a speedup over a competition backend.

## Reproduction

From the repository root, use a fresh destination for each order and
proof. On Windows add the executable suffix as appropriate.

```sh
python -B -m np.native_sat.build --frontend-only
python -B -m np.native_sat.separators input.cnf order.txt --best-of
np/tmp/native-sat-v1/atlas-front --width=20 --order=order.txt --lrat input.cnf proof.lrat
```

Add `--incidence` to the planner for incidence dissection. Omit
`--best-of` for the separator order alone. Exit codes 10, 20 and 0 mean
SAT, UNSAT and UNKNOWN. For the independent Python implementation use
`np.native_sat.bucket.solve(n, rows, order, proof=stream)` with a text
stream. It returns a signed model or None and writes LRAT only on UNSAT.

```sh
python -B -m unittest np.benchmarks.atlas30.test_evidence
cd np/formal
lake build NPFormal.BucketElimination
```

For the native replay, obtain the pinned proof tools with
`python -B -m np.native_sat.build --fetch --dependencies-only` and build
the frontend as above. The experiment ran on Linux with GCC 11.5 and
a per-process virtual memory limit of 4,100,000 KiB. Use the original
[2.7 build instructions](../atlas29/README.md) to match the toolchain.
The archived digests identify the builds. The legacy frontend version
string is insufficient. Run these modules from the repository root.
Each measurement prints JSON. Store it separately from the checked-in
records.

```sh
python -B -m np.benchmarks.atlas30.exercise
python -B -m np.benchmarks.atlas30.inputs
python -B -m np.benchmarks.atlas30.retired
```

For the earlier controls run `np.benchmarks.atlas30.baseline` and
`np.benchmarks.atlas30.symmetry` with the original 0390b29 frontend,
rewrite tool and backend in the working cache before rebuilding the
new frontend. The baseline verifies the frozen 2.7 solver hashes.
For a single saved refutation use the frontend with
`--lrat INPUT.cnf NEW.lrat` and run the pinned checker on the raw CNF
and proof. Leave out `--width` for the four structural cases.
