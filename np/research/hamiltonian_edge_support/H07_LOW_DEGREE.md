# H07 compact branches and fixed-neighborhood minima

H07 converts a simple undirected graph on $n$ vertices with $m$ edges into a
directed one. A source witness is rooted at vertex zero and counted once under
reversal. A target witness is a rooted directed cycle. The construction
chooses the lowest-label vertex of minimum degree as its anchor. Write $d$ for
that degree.

| Branch | Target vertices | Target arcs | Witness contract |
| --- | ---: | ---: | --- |
| Source order below three, or $d<2$ | 0 | 0 | Both witness sets empty |
| $d=2$ or $d=3$ | $n$ | $2m-2$ | Exact bijection |
| $d\ge4$ with $P=d(d-1)/2$ | $n+24P-3$ | $2(m-d)+51P-6$ | Guarded-port construction. Whole-reduction Lean proof pending. |

The high-degree branch now has separate checked local proofs for row endpoints,
paired clause detours, and agreement between adjacent occurrence directions.
[Guarded-row proofs and replay](../hamiltonian_guarded_ports/README.md)

## Ordinary witnesses and parameters

For degree two or three, sort the anchor's neighbors and let $\ell$ and $r$
be their extremes. Bidirect the source and delete $\ell\to a$ and $a\to r$,
where $a$ is the anchor. Every tour uses two distinct neighbors of $a$. Of
its two orientations, exactly the one that leaves toward the smaller and
returns from the larger survives. The output witness stays rooted at zero.
The decoder canonicalizes its reversal orbit. The registered compact branch at
degree three saves 69 vertices and 143 arcs against the previous selector.
[Degree-two proof](DegreeTwoHamiltonian.lean) · [Degree-three proof](DegreeThreeHamiltonian.lean)

The checked frontend scans labels using the key $n\deg(u)+u$, which orders
vertices by degree and breaks ties by label. The Lean proof packages ordinary
source and target witness maps for the empty, degree-two, and degree-three
branches. It verifies both inverse laws, the shared two-arc emission, and the
vertex and arc formulas. [Frontend and parameters](H07Frontend.lean)

## Two size comparisons

**At a given positive degree-two source.** Keep all labels and preserve
bidirection away from the anchor. Any positive target formed by deleting
anchor arcs needs the two incident arcs used in one direction by its tour.
Thus decision and exact counts require at least $2m-2$ arcs. A strict integer
factor forces both orientations of every source witness and retains all four
anchor arcs. H07 and H04D attain the respective bounds.
[Degree-two pointwise comparison](DegreeTwoMinimum.lean)

**For a rule that must work on every graph with a fixed anchor neighborhood.**
The rule chooses its permitted incoming and outgoing arcs once for that
neighborhood and retains both directions at every other edge. For each
neighbor pair, Lean builds a ring through the pair and adds the remaining
required anchor edges. In the enlarged graph, both designated neighbors
still force their original incidences. Consequently the original ring
remains the only canonical cycle. This probe has zero, one, or two target
witnesses, exactly the number of admitted pair orientations.
[Probe construction](AnchorPairProbes.lean) · [Complete probe counts](AnchorPairCounts.lean)

A decision-correct rule can remove at most one incoming arc and one outgoing
arc. Otherwise some pair loses both orientations. Exact correctness further
allows at most one neighbor with both arcs retained. This forces $d\le3$.
The extreme-arc mask attains the decision bound $2m-2$ at every $d\ge2$ and
attains the exact bound at degrees two and three. The larger-degree decision
mask has a proof and remains a research option. Strict integer recovery
retains every arc, so its unique target is bidirection, of size $(n,2m)$
with divisor two. These bounds assume fixed labels, the stated neighborhood
dependence and preservation of all nonincident arcs.
[Pair contracts](AnchorPairContracts.lean) · [Exact arc formula](AnchorPairSizes.lean)

## Replay and scenario selection

The focused audit replays all simple graphs through order five, a degree-two
ring, a degree-three source with anchor at vertex one, and two disjoint
four-cliques. It checks complete ordinary witness inventories, both inverse
maps, exact emitted parameters and candidate incident-arc masks. A separate
test covers every incident-arc mask on 35 one-pair probe graphs through order
six. [Source-hashed audit](../../results/hamiltonian-arc-support-lean.json)

The audit checked 205 Lean declarations. It replayed 28 degree-three graphs
and 141 round trips through each inverse law in that branch. It counted 5,600
incident-arc masks on compact sources and 13,952 masks on the one-pair probes.

The registry prefers the compact exact output through degree three. Its
K5 control retains both contracts above that threshold. H07 gives 12
witnesses in the larger exact layout, and H04F gives 24 in the smaller
bidirected layout. [Count evidence](../../results/counting_examples.json)

## Effect on the rooted Hamiltonian-to-SAT encoder

For minimum degree two or three, composing compact H07 with the directed
rooted position encoder preserves exact counts. The existing undirected
encoder uses $\binom{n-1}{2}$ binary reversal clauses. The compact route
uses $2n$ additional binary adjacency clauses, one per removed arc and tour
position. Thus the original-minus-compact differences are
$\binom{n-1}{2}-2n$ clauses and twice that many literals. The variable count
and maximum clause width agree for both the raw SAT and 3-SAT forms. The
compact route saves clauses and literals from order seven onward.

An independent replay checked the parameter differences and a complete
witness round trip on 42 profiles spanning orders three through sixteen.
This compares the current position-matrix layouts. Route admission and
smaller graph-specific SAT encodings are separate work.
[Position-matrix formulas](../hamiltonian_matrix_proof.md)
