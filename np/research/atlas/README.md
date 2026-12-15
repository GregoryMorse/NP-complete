# Atlas comparison classes

The [comparison index](comparisons.csv) contains **390 ordered pairs** with an exact final-stage comparison. We hold the earlier compiler fixed and compare encodings at the indicated interface. A separate [finite portfolio audit](PORTFOLIO.md) compares complete programs for these same pairs. It combines with the original 2,065 pairs and 45 additional [identity optima](IdentityCost.lean) to give [2,500 scoped audits](../../optimality_atlas.json).

The [Lean file](Scopes.lean) verifies mathematical bounds and some local witness maps. In particular it checks the asserted OR, the exhaustive local square calculation and the additive equality condition. Its general theorems assume facts about the compiler such as complete support, minimality of the retained records, path lengths or disjointness. The arguments below explain these facts for the [Python passes](terminal.py). Their executable correspondence to Lean remains open. The CSV identifies scope and the supporting lemma. It is not a certificate of a kernel-checked end-to-end implementation.

For 289 of these 390 pairs, the [computed bases](basis/README.md)
supply stronger results. Lean constructs the retained rows and proves
minimality under single-row justification for the clause and linear
passes. This also prices three fixed layouts fed by the clauses. A
separate conflict-graph bound covers the Boolean condition in the
Steiner star shortcut. Each result keeps the earlier stages fixed.
The Python implementation is checked against the Lean computations
on the recorded inputs.

Another 49 pairs share the [compact Max Cut compiler](square/README.md).
Its Lean implementation proves exact counts and vertex and edge minima
under private enforcement. The [permutation-cover compiler](covers/README.md)
supplies 25 more. The [set compiler](sets/README.md) minimizes requirements
and incidences for ten additional pairs. The [six remaining classes](interfaces/README.md)
cover 17 matching, coloring, cost, numeric and Boolean programs. All
**390 of 390** pairs have stronger bounds within their stated classes.
The [original index](comparisons.csv) keeps its earlier lemma names.
The proof map links the additional theorems to the specific alternatives
that attain their bounds.

## What may change

All counts below refer to distinct ordered source and target pairs. The stated metric is a property of the final output. No lower bound is claimed for arbitrary changes to the earlier steps. In particular, a smaller variable count can trade off against coefficient widths or graph density.

| Class | Pairs | Fixed interface and minimized measure |
|---|---:|---|
| Clauses | 75 | Retain the output variable universe. Minimize clauses and occurrences under single-clause subsumption. |
| Gates | 47 | Feed that clause basis to the shared-inverter, one OR per nonsingleton and final AND compiler. Minimize gates and wires. |
| QUBO penalties | 49 | Retain the private OR chain and binary terminal. Minimize variables. |
| Clique partition palette | 49 | Retain the complementary palette graph, shared negative literals and four vertices per binary update. Minimize vertices. |
| Linear bounds | 69 | Retain columns and compare rows with identical left-hand sides and relations. Minimize rows and nonzeros. |
| Signed contacts | 49 | Retain the cut polynomial and private unit contacts. Minimize vertices and edges subject to strict local enforcement. |
| Permutation covers | 25 | Retain vertices and all admissible cycle covers including subtours. Minimize adjacency support. |
| TSP costs | 4 | Retain cities and the dense unsigned encoding. Minimize weight and budget widths. |
| Set obligations | 10 | Retain indexed choices, budget and one-record justification. Minimize requirements and incidences. |
| Triple constraints | 2 | Retain literal multisets up to position order and, for NAE only, simultaneous sign reversal. Minimize triples. |
| Color compatibility | 3 | Retain domains and each local pair table. Minimize edges. |
| Triple capacity | 2 | Keep room for k disjoint triples in the ambient universe. Minimize coordinates. |
| Numeric scales | 3 | Compare positive integer multiples of each primitive direction. Minimize unsigned field widths. |
| Conflict pairs | 3 | Retain indexed triples and their full pair compatibility before imposing the size bound. Minimize edges. |

### Irredundant records

After deleting tautologies and repeated literals, a clause justifies itself and every containing clause. Require a competitor to keep a subfamily and to justify each old clause by **one** retained clause. Every inclusion-minimal clause is then mandatory. Repeatedly descending to a proper subclause terminates and yields such a justification for every old clause. The minimal family is contained in every competitor. The Lean lemma `basis_minimum` transfers this to any nonnegative additive price and preserves all satisfying words. Implication by combining several clauses lies outside this class.

For circuits, both the set of shared negative variables and the count of nonsingletons are monotone under inclusion of clause families. An AND of arity at least two adds one gate and one wire per child. A clause of width d costs max(0,d−2) private QUBO variables or 4 max(0,d−1) palette vertices. The same monotonicity holds for the shared negative vertices. The no-clause case and contradiction shortcuts have fixed encodings. In particular a retained empty clause forces the contradiction branch.

For a fixed oriented linear left side, a smaller upper bound or a larger lower bound implies all weaker bounds. Equality rows are only merged at identical right sides. For exact cover, duplicate incidence columns impose identical equations. For covering, fewer candidate choices give a stronger requirement. For packing, more choices in an at-most-one group give a stronger requirement. Groups with fewer than two choices impose no packing restriction. No indexed witness choices are merged. Triple normalization uses the symmetry group of the respective predicate.

### Circuit output assertions

The [compiler](../circuits/asserted.py) keeps every primary input, folds Boolean constants and opposite literals, then pushes the required signal backward. An AND required true needs all inputs true. An OR required false needs all inputs false. The opposite polarities need one clause. A required XOR needs the two clauses encoding inequality, and its negation encodes equality. Internal signals referenced in disjunctions keep full functional definitions, even if they are also asserted elsewhere. Induction on the gate order gives a unique extension to those wires. Long clauses use functional prefix ORs for 3SAT. The final inclusion pass preserves all words.

For `x₁ ∨ x₂`, even allowing existential helpers, zero clauses cannot reject 00. An empty clause would also reject 01 and 10. A single literal cannot distinguish 00 from both of those accepted inputs under projection. The single two-literal clause attains both lower bounds with no helper. Lean checks the argument and the exact two-input clause. This theorem concerns an asserted OR. A reusable output wire requires additional clauses.

### Private squares for Max Cut

The preceding [cut recipe](../../transforms/cuts.py) supplies an integer threshold and signed pair coefficients. Fix this polynomial, including the reference vertex. Let U be the sum of absolute coefficients, D the number of positive pairs and C = U − D. One positive contact per positive pair can use a direct edge. Each remaining unit scores with an edge to a private clone. The clone must match the second endpoint for a positive term and oppose it for a negative one.

Place the clone opposite the endpoint on a four-cycle for equality, adjacent for negation. Given both original bits there is exactly one way to cut all four hard edges. A wrong clone loses at least two edges and can gain at most one contact. The best score is four plus the desired unit score. Lean checks every local case with `square_fiber`. The lemma `bank_fiber` shows equality in a sum requires equality at every contact. As in the original recipe, the adjusted soft score is its threshold minus a nonnegative scaled penalty. Reaching the new threshold forces zero penalty and all contacts tight. The reference stays on side zero and no new multiplicity arises.

The [stronger guard theorem](square/README.md) allows an arbitrary simple private graph per clone. A strict win against a one-edge gain needs at least four guard edges and two helpers. For B original vertices the optimum is **B + 3C vertices, D + 5C edges**. Add 4C to the adjusted soft threshold. Unit-only inputs use independent pins, and the empty-clause and conflicting-unit branches attain zero vertices and edges. Shared enforcement and changes to the signed polynomial remain open.

### Support, capacity and widths

For spanning paths add one dummy vertex to close the path, restricting its two incident directions for prescribed endpoints. For undirected graphs include both orientations. A permutation cover is a perfect matching of outgoing to incoming copies. If none exists, the empty support suffices. Otherwise fix a matching and contract its matched pairs. An arc is in some perfect matching precisely when it is a matched loop or belongs to an alternating cycle, equivalently when its contracted endpoints are in the same strongly connected component. Necessity follows by taking the symmetric difference with the fixed matching. Sufficiency follows by exchanging along the cycle. Project supported arcs back to physical edges and discard dummy edges. Every Hamiltonian tour is a cover. Removing unsupported edges preserves every tour, and every supported edge is required by some cover. The longest-walk applications require a spanning threshold.

[CoverSupport.alternating_iff](covers/CoverSupport.lean) checks the
component criterion for any perfect matching. [CoverTable](covers/CoverTable.lean)
computes the least physical edge set with a verified search.
[CoverWalks](covers/CoverWalks.lean) checks exact typed witness composition
for all seven target relations. See [the scope and replay](covers/README.md)
for threshold conditions and independent enumeration results.

The same union lower bound applies to required pair edges. A coloring edge imposes a restriction exactly when the two declared domains intersect. For indexed triple conflicts, a pair test detects each forbidden pair in an independent set, each forbidden jointly omitted pair in a vertex cover, and each required compatible edge for clique. These are local compatibility requirements before imposing any budget. For perfect matching to X3C and threshold 3DM, k disjoint triples use 3k distinct positions. The two direct maps use 3k. Capacity is required even on no instances, where acceptance alone cannot force this order.

Zero and one edge costs with budget zero attain the one-bit field floor of the fixed TSP format. For unsigned subset sum, partition and knapsack vectors, division by the common gcd preserves the test when the scalar bound is included. Knapsack uses separate divisors for profits and weights. The zero vector uses divisor one. Every positive integer multiple of a primitive vector has pointwise no smaller entries and therefore no smaller field widths.

## Reproduce

From the repository root run `lean -M1300 np/research/atlas/Scopes.lean` with the project toolchain. The identity file additionally needs the compiled NPFormal modules. Then run the commands below.

```shell
python -m np.atlas.build
python -m np.research.atlas.audit
python -m unittest np.tests.test_atlas_terminal np.tests.test_reduction_atlas np.tests.test_sat_tours
```

The tests replay a worked conversion for every indexed pair, check both boundaries, compare small witness sets independently, and inspect proof anchors. The atlas build checks forward and inverse images for the displayed witnesses. Larger target counts use their counting contracts. Finite tests cannot replace the remaining formal correspondence proofs.
