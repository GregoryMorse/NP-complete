# Optimal rank encodings for independent choices

The SAT, 3SAT, and signed binary ILP constructors accept an indexed
source with a reversible rank of size `15*2^b`. The rank and its
inverse are computed from the source structure. They use no witness
enumeration.

## Source guards and rank maps

The conflict graph must be a disjoint union of cliques. The threshold
equals the number of components, so each witness chooses exactly one
index in each component. This applies to Independent Set and to the
conflict graphs of Set Packing and threshold 3-Dimensional Matching.
For Clique, construct conflicts from nonedges. For Vertex Cover,
complement the witness mask and subtract the cover bound from the graph
order. Components are ordered by their least index, and the indices
within a component are in increasing order.

If component sizes are `d_0,...,d_(s-1)`, the witness count is
`q=prod_i d_i`. The choice in component `i` is the digit
`r_i` in `0..d_i-1`. Its contribution to the rank is
`r_i*prod_(j<i) d_j`. Division and remainder recover every digit.
The same rank incorporates free slots for feasible laminar Exact Cover.
There the minimal incident-row supports give the digits, empty rows
give the free slots, and each row in the remaining support is forced
off. The count equals the product of the digit sizes times
`2^f` for `f` free slots.

Lean proves the saturation condition and the product count for supplied
components. Its executable guard checks coverage, the signed threshold
and every pairwise conflict. The Python front end finds candidate
components by verifying equality of their closed conflict neighborhoods.
The cover front end uses the existing checked laminar layout.
[Rank proof](BlockRanks.lean) · [Source guards and codecs](FifteenChoiceRoutes.lean).

## Target sizes

The SAT frontier has exact points `(b+4,1,4,4)` and
`(b+5,3,6,2)` in variables, clauses, literal occurrences and width.
The latter attains all width-three minima. Strict uniform count
recovery adds one variable to each vector and the construction has
divisor two. The strict lower bounds allow all integer divisors
greater than one.

For binary ILP, use `b` free variables and four active variables.
The single inequality is the negative sum of the four active variables
bounded above by minus one. Its coefficients and RHS fit one bit each
in the signed format. The exact vector in variables, rows, nonzeros,
coefficient bits, RHS bits and dense payload is
`(b+4,1,4,1,1,b+5)`. Strict factor two gives
`(b+5,1,4,1,1,b+6)`. The rank codec complements the four active bits
when passing between the cutoff and the ILP row.

Lean proves all six ILP coordinates are minimal simultaneously under
each count contract. The Boolean assignment capacity bounds the number
of variables. At least one row is necessary because the positive
count is divisible by 15. After unused columns are removed, the
reduced count remains divisible by 15, forcing at least four active
columns and hence four nonzeros. Positive coefficient and RHS widths
complete the dense payload bound. The decision output is the true
zero-variable, zero-row tape with unit field widths and zero payload.
The ILP proof also applies to the five previously verified count-60
source families across walks, Hamiltonian paths and cycles, and TSP.
[ILP constructions and lower bounds](RankedFifteenILP.lean) · [CNF bounds](../long_walks/RankedFifteenFrontier.lean) · [Python encoders](fifteen.py).

The 60-witness laminar cover replay gives `(7,3,6,2)` in 3SAT,
compared with `(14,24,54,3)` from the default incidence compiler on
the same input. For Independent Set on five cliques of sizes
`5,1,2,3,2` at threshold five, the ordinary ILP compiler gives
`(13,16,43,2,2,448)`. The rank compiler gives `(6,1,4,1,1,7)`.
Independent enumeration gives 60 models in both reductions of each
source.

### Knapsack and Subset Sum

These constructors use the same guarded source ranks. The target
vectors below use the registered unsigned field conventions. For
Knapsack the order is `(n,b_w,b_p,b_W,b_P,integer_payload_bits)`.
For Subset Sum it is `(n,b_a,b_T,integer_payload_bits)`.
For choice blocks of sizes `d_i` and `f` free source slots,
`b=f+sum_i v2(d_i)`, where `v2` is the exponent of two dividing
an integer. The guarded walk, Hamiltonian and TSP cases have `b=2`.

| Target layout | Item data and bound | Exact vector | Strict factor-two vector | Decision vector |
|---|---|---|---|---|
| Knapsack | Four unit profits, zero weights, zero capacity, goal one | `(b+4,1,1,1,1,2b+10)` | `(b+5,1,1,1,1,2b+12)` | `(0,1,1,1,1,2)` |
| Subset Sum, compact | Six unit weights, target two | `(b+6,1,2,b+8)` | `(b+7,1,2,b+9)` | `(0,1,1,1)` |
| Subset Sum, one target bit | Fifteen unit weights, target one | `(b+15,1,1,b+16)` | `(b+16,1,1,b+17)` | `(0,1,1,1)` |

Unspecified item fields are zero. The counted targets have `b` free
items and the strict targets have one additional free item that carries
the tag. Each layout ranks the 15 active masks by increasing binary
value, with the free bits representing the remainder of the source rank.
The decoder retrieves the source witness and the tag, and division by
two recovers the source count. The decision targets use an empty item
tape and zero thresholds.

The source guard computes the digit sizes without enumerating witnesses.
The count has at most one more bit than the number of indexed choices,
and the target codecs use a fixed 15-mask table and arithmetic on the
rank. In particular, the encoders allocate an item tape linear in `b`
and never allocate a table of size `15*2^b`.

Lean proves simultaneous Knapsack minima and the two incomparable
Subset Sum frontier points. The comparison class is every unsigned
target with the required model count under the stated indexing and field
conventions. The strict comparison ranges over every integer divisor
greater than one. The rank guards give these bounds for 22 already
scoped source-target cells.
[Knapsack proof](RankedFifteenKnapsack.lean) · [Subset Sum proof](RankedFifteenSum.lean) · [Python encoders](fifteen_numeric.py) · [Replay](../../results/ranked-choice-fifteen-numeric-lean.json).

### Labeled and normalized 3-coloring

The same source guards and the same value of `b` apply. Vertices
and edges have the following closed sizes. Decision outputs use
the empty graph in both conventions.

| Target convention | Exact `(n_v,m_e)` | Strict `(n_v,m_e)` | Strict divisor |
|---|---|---|---|
| Labeled, `b=0` | Impossible | `(5,5)` | 2 |
| Labeled, `b>0` | `(b+4,b+4)` | `(b+5,b+4)` | 3 |
| Normalized | `(b+6,b+5)` | `(b+7,b+5)` | 3 |

The palette has three colors and a two-bit palette field. Each
counted output has two bits per vertex color, with no precolors.
The empty decisions keep the same palette field and have zero
witness bits. Their color field is two bits for labeled output
and one bit for normalized output.
The normalized convention uses first-occurrence labels. The
constructed graph has an edge between its first two vertices,
so fixing their colors to zero and one implements this convention.
All added leaves have one binary color choice relative to their
parent. An added isolate gives an independent ternary choice.
At the labeled `b=0` boundary, the 30 cycle words are indexed by
the source rank and a binary tag.

Lean verifies the labeled size minima over all undirected target
graphs in the labeled coloring representation. A reusable forest
codec splits off root colors and bounds the remaining witness bits
by the number of parent edges. It also checks the equality case
for forests and the parity of the root-fixed count whenever an
edge is present. The strict lower bound covers every divisor
greater than one. The normalized lower bound uses the first
vertex of a different color to rank the palette permutation.
Every normalization on a graph with an edge has six labeled
extensions. For an edgeless graph, the count formula includes
the monochromatic orbit and excludes a positive multiple of
15. These facts give the normalized minima over all target
graphs under the normalized witness convention.
[Labeled bounds](RankedFifteenColorMinimum.lean) · [Normalized bounds](RankedFifteenNormalizedMinimum.lean) · [Forest codec](../color_tables/ForestColorCounts.lean) · [Palette orbit codec](../color_tables/ThreeColorOrbits.lean) · [Python encoders](fifteen_coloring.py).

### Independent Set, Vertex Cover and Clique

The inactive layout uses a disjoint three-vertex path and edge,
with `b` isolated vertices. Let `n=b+5` for exact counting
and `n=b+6` for strict factor-two recovery. In that layout,
Independent Set emits `(n,3,0)` in vertices, edges and threshold.
Vertex Cover emits `(n,3,n)`. Clique emits
`(n,n*(n-1)/2-3,0)`. Decision outputs have all three coordinates
zero. The signed threshold field uses the declared threshold's
minimum signed width. There is one witness bit per vertex.

For the minimum-order layout, put `e=b` for exact counting
and `e=b+1` for strict recovery. At order `n=e+4`, search
for a threshold `k` whose binomial tail equals `15*2^e`.
When it exists, the output has no conflicts. Independent Set
then uses `(n,0,k)`, Vertex Cover uses `(n,0,n-k)`, and
Clique uses `(n,n*(n-1)/2,k)`. Otherwise the encoder uses the
inactive layout. A count of 15 uses the nonempty four-bit
cube. A count of 120 uses seven free vertices and threshold two.

The Python encoder ranks threshold subsets by the counts in
their first-bit branches. Those counts are computed with a
quadratic Pascal table. The other encoder ranks one of the
15 five-bit core masks followed by the free bits. Strict
recovery joins the source rank with a low binary tag, and the
decoder recovers both before dividing out the factor.

Lean proves the vertex minimum over every signed target threshold
and, for strict recovery, every integer divisor greater than one.
The inactive layout simultaneously minimizes vertices and
conflicts when thresholds are inactive. The conflict coordinate
is the edge count for Independent Set and Vertex Cover, and
the missing-edge count for Clique. A separate two-conflict
count spectrum restricts candidate improvements with active
thresholds.
[Order proof](RankedSubsetOrder.lean) · [Inactive bounds](SubsetCountBounds.lean) · [Sparse counts](SparseThresholdCounts.lean) · [Python encoders](fifteen_subset.py).

For Independent Set and Vertex Cover, the actual vertex–edge frontier
through any vertex budget follows from four sparse layouts and one
baseline. Use the inactive three-edge graph at exponent `e=b` for
exact counts or `e=b+1` for strict recovery. Every other
undominated size pair comes from an edgeless graph, one edge, a
two-edge path, or two disjoint edges, with isolated vertices appended.
For order `n` and minimum subset size `k`, write
`T_j = T(n-j,max(k-j,0))` for the binomial tail on the remaining
vertices. The four counts are `T_0`, `T_0-T_2`,
`T_0+T_3-2*T_2` and `T_0+T_4-2*T_2`.
Keep count `q=15*2^b` in exact mode and positive multiples
`d*q` with integer `d>1` in strict mode. The reported graph size is
`(n,|E|,k)` for Independent Set and `(n,|E|,n-k)` for Vertex Cover.
The threshold width is the minimum signed width and the witness width
is `n`.

The bounded scan returns every undominated size pair within its
vertex budget. Each returned pair is nondominated against targets
of any order, since domination requires a competing vertex count no
larger than the returned one. The vertex budget bounds the output
size and the search for additional points. A complete unbounded
frontier fits within `15*2^e-1` vertices. At that order, the edgeless
target with minimum subset size one below the order has exactly
`15*2^e` witnesses and dominates every larger graph. This cutoff
can be exponential in the bit length of the source count. Python scans a quadratic
number of arithmetic entries in that budget and ranks each constant
size core followed by its threshold suffix. Lean proves the inverse
witness maps and the dominance statements over all simple target
graphs, all signed thresholds and every admissible divisor.
[Layout and count proof](SparseSubsetLayouts.lean) · [Frontier proof](SubsetEdgeFrontier.lean) · [Python portfolio](fifteen_subset_frontier.py) · [Replay](../../results/ranked-choice-fifteen-subset-frontier-lean.json).

### Physical edges for Clique

The physical edge search uses only the vertices incident to an
edge. If a target has order `n` and `m` edges, its compact
graph `H` has at most `min(n,2*m)` vertices and exactly `m`
edges. Write `C(H,k)` for the cliques of size at least `k`
on the compact graph. For every signed threshold `k`, the target
count is `C(H,max(k,2)) + [k<=1]*n + [k<=0]`.
Lean checks both maps for the compact graph and isolate padding.

At `k>=2` use the compact graph with the original threshold.
At `k=0` or `1` let `c=C(H,2)+1-k`. For source count `q`,
the exact candidate order is `q-c` when it is at least `|V(H)|`.
The smallest strict divisor on this core and threshold is
`d=max(2,ceil((|V(H)|+c)/q))`. The output has `d*q-c` vertices.
All candidates retain the core edge count and give one witness bit
per emitted vertex. They rank empty and singleton witnesses first,
then edge-supported cliques. Exact witnesses and strict tags use
the same ordering. Lean proves the inverse maps and the count and
size formulas.

The minimum-order reference dominates any target with at least as
many edges. At the other extreme an edgeless target at threshold zero
dominates larger orders, with cutoffs `q-1` and `2*q-1` in exact and
strict mode. The Python census searches through caller-supplied
vertex and edge budgets. It enumerates connected cores and keeps one
graph per signature of order, size and clique counts by cardinality,
then combines the component signatures. A complete census within the
budgets gives the size frontier there. Each returned point is
nondominated against graphs of any size. The census can be exponential
in the edge budget. Count 15 has complete exact and strict frontiers.
The exact count-30 case shares the strict count-15 targets. The
exact count-60 and strict count-30 cases share eighteen vertex–edge
tradeoffs. The compiler constructs them directly, from the 59-vertex
edgeless graph to the seven-vertex graph with 17 edges. Lean proves
the attainable orders, all target counts, and that every eligible
graph attains or is dominated by one of the eighteen sizes.
[Count-60 frontier](CliqueSixtyFrontier.lean) · [Size vectors](../../RESEARCH_RESULTS.md#rr094-complete-physical-edge-frontier-at-clique-target-count-60).
[Core proof](CliqueSupport.lean) · [Padding and count formulas](CliquePadding.lean) · [Comparison](CliqueCoreFrontier.lean) · [Witness maps](CliqueIndexed.lean) · [Python compiler](fifteen_clique_frontier.py) · [Replay](../../results/ranked-choice-fifteen-clique-frontier-lean.json).

The compiler first writes `m=a*(a-1)/2+r`, with `0<=r<a`.
The maximum number of nonsingleton cliques is
`C=2^a+2^r-a-2`. A complete graph on `a` vertices with one
additional vertex joined to `r` of them attains it. When `r=0`,
the additional vertex can be omitted. For a required count `R`,
every target needs at least `R-C-1` vertices. The compiler skips
an edge count if that minimum exceeds the budget. It emits the
padded colex graph at threshold zero when the minimum fits its
core. In exact mode `R=q`, and in strict mode `R=2*q`, so
this branch already compares with larger divisors. The core
census handles cases left unsettled by the bound.
[Known extremal theorem](https://arxiv.org/abs/math/0602191) · [Lean capacity](CliqueCapacity.lean) · [Attainment](CliqueColex.lean) · [Small frontiers](CliqueVerifiedLayouts.lean).

For `R=15*2^e`, padding attains the order bound at **every** edge
count below `choose(e+4,2)`. The capacity strictly increases, so a
binary search finds the first order within the vertex budget. All
remaining sparse sizes through the edge budget are Pareto optimal.
This statement applies even when no complete graph of order `e+4`
has the required count. If a threshold on that complete graph gives
`R`, it supplies the final point and dominates the entire denser range.
This happens for `e=3` at threshold two, giving 22 points for exact
count 120 and strict count 60. The compiler does not need a core
census in that case. The sparse search and the cost of constructing
the requested output graphs are separate. Orders can grow exponentially
in the exponent.
[Proof](CliqueCompleteFrontier.lean) · [Sizes and scope](../../RESEARCH_RESULTS.md#rr095-sparse-clique-frontiers-and-the-complete-count-120-case).

## Verification

Replay checks 18 choice-source profiles and six graph and tour ILP
profiles. It matches 84 complete target inventories, 5,454 Lean
witness round trips, and 36 counted tapes on larger profiles. The
large Exact Cover profile has 128 free slots. The seven rejection
cases exercise relaxed and impossible thresholds, a nonclique
conflict component, crossing supports, missing elements, infeasible
laminar supports, and a count outside the required class.
[Replay and hashes](../../results/ranked-choice-fifteen-lean.json).

The numeric replay reuses the same 24 source profiles with three
target layouts. It compares all assignments on 108 small counted
targets and samples both witness directions on 36 larger tapes.
Its 7,614 witness round trips include every tag on the small
strict targets. The small exact inventories match the original
counts, and every strict inventory doubles a positive source count.
[Numeric replay and hashes](../../results/ranked-choice-fifteen-numeric-lean.json).

The coloring replay checks 66 complete counted targets and six
refusals of the impossible labeled exact count. It compares 6,540
counted witness round trips with Lean, including 20 sampled
larger targets. The four targets at exponent 128 use sampled
Python checks because the executable Lean replay exceeded its
time budget there. The kernel-checked formulas and witness
equivalences quantify over every exponent.
[Coloring replay and hashes](../../results/ranked-choice-fifteen-coloring-lean.json).

The separate palette replay enumerates every graph through order
four and four additional profiles. It compares all 521 normalized
witnesses and 2,010 labeled round trips, including graphs whose first
two vertices have no connecting edge. All seven edgeless counts
match the formula or the empty-graph case.
[Normalized orbit replay and hashes](../../results/ranked-choice-fifteen-normalized-lean.json).

The graph-subset replay checks 228 complete counted target
inventories and 16,740 cross-language witness round trips.
The two larger exponent classes use sampled Python checks.
The sparse replay checks 747 combinations of graph layout,
signed threshold and target convention, including both ways
for two conflicts to intersect.
[Graph-subset replay and hashes](../../results/ranked-choice-fifteen-subsets-lean.json).
