# Longest simple paths and cycles: count every qualifying witness

Ranks 51-52 use [LongestWalk](families/walks.py), a simple undirected labeled graph and a signed lower bound k measured in vertices. Path witnesses are nonempty vertex tuples with no repeated vertex, adjacent consecutive vertices, and first<last unless singleton. Cycle witnesses have at least three vertices, include the closing edge, start at their minimum vertex and have second<last. Thus reversal, and cycle rotation, are quotiented explicitly. Empty graphs have no witness even when k<=0. Negative k permits every structurally valid nonempty path/cycle.

Parameters record n_v,m_e,k,b_k, minimum structural length, vertex ID width, endpoint and integer payloads, and the variable-length tuple convention. A witness has at most n vertex IDs plus an encoded length. Directed, repeated-vertex, empty-path and weighted variants are separate relations. The primary compendium longest-path review measures edges; its decision threshold and ordered-path counts require a separate alias audit.

## Exact incoming inclusions

LW01 preserves a nonempty undirected Hamiltonian-path graph and sets k=n. A qualifying simple path then uses every vertex, preserving the canonical tuple. The existing empty Hamiltonian-path relation has one empty witness; it maps to the singleton graph at k=1, with explicit inverse () <-> (0,). The new longest-path relation itself does not acquire an empty witness.

For cycles the graph is unchanged and k=n. The common minimum-three-vertex convention already makes both sides empty on orders below three. No gadget, multiplicity factor or division is needed. These are direct maps N=n,M=m,K=n, with the stated singleton exception for empty Hamiltonian paths.

## Exact direct SAT compiler

Let l=max(k,1) for paths or max(k,3) for cycles. If l>n, or every component is smaller than l, emit false. Forests have no cycle witnesses. A singleton path emits true. On an edgeless graph the only qualifying paths are singletons: encode their vertex ID in ceil(log2(n)) input bits, with direct upper-bound clauses. The raw CNF variable count in this scenario attains the information lower bound 2^N>=n. Width-three splitting can add determined helpers.

Other cases use n position rows. The first l rows choose a real vertex; each remaining row can choose a real vertex or sentinel n. Exactly-one constraints, a monotone sentinel suffix, distinct real vertices and consecutive adjacency give a unique length and tuple. Sentinel repetitions are padding, not extra choices. An endpoint-order condition selects one path reversal. For cycles, minimum-root constraints and second<last select one rotation/orientation, and a conditional closing-edge constraint checks the actual last real position.

Every source witness has exactly one padded tuple and one full set of functional counter/split values. Every target assignment decodes to its unique valid source tuple. The compiler shares exactly-one and clause-splitting kernels with other families; it calls no source solver or public reduction chain.

For a nonconstant raw direct form with n>=2 define

    C = binomial(n,2)
    I = n^2+n-l
    D = l*C+(n-l)*binomial(n+1,2)
    Q = max(n-l-1,0)
    R = n*C
    H = n(n-1)-2m
    t = n-max(1,l-1) for paths; n-l+1 for cycles.

Then the path form has

    n_SAT = I
    m_SAT = n+D+Q+R+(n-1)H+t*C
    L_SAT = I+2D+2Q+2R+2(n-1)H+(3t-1)C.

The cycle form additionally has (n-1)C+tH clauses and 2(n-1)C+(3t-1)H occurrences. These account separately for root-minimum and terminal-closing constraints. Compact rows and <=3-CNF splitting use [exact gate recipes](encodings/recipe_sizes.py). The full [formula ledger](reduction_formulas.json) records constant/sparse scenarios, clause widths, all object counts and integer/ID widths. Actual Pareto filtering deduplicates equal encodings; the API does not claim a global minimum-size compiler.

## Width-three route minima for the live layout

The wide raw clauses assert that at least one entry is selected in a position
row. The binary pair exclusions ensure that exactly one is selected. On
such a clause, each short-chain bit is forced to record whether the selected
literal has appeared. Lean proves that every short-chain model satisfies the
omitted full-definition implications, and supplies both ordinary witness
inverses. The same proof applies to signed and repeated literals when each
pair of occurrences has a binary exclusion. The Python checker verifies
these exclusions before using the short chain. An unrestricted four-literal
OR provides a control with 15 source models and 24 short-chain models.
[Guard and codec](research/mixed_radix/GuardedDecisionPrefix.lean) · [Executable guard](research/mixed_radix/guarded_prefix.py).

Let `l` be the minimum allowed length and `n` the graph order on the live
branch. There are `l` rows of arity `n` and `n-l` of arity `n+1`. Define
`a(d) = max(d-3,0)` and `b(d) = binom(a(d),2)`. Then
`A = l*a(n) + (n-l)*a(n+1)` and `G = l*b(n) + (n-l)*b(n+1)`.
In terms of the raw direct vector `(I,M_raw,L_raw,K_raw)` above, the
native vector is `(I+A, M_raw+A-G, L_raw+2A-2G, min(3,K_raw))`.
If the native compact output has vector `(N,M,L,K)`, the exact finished
vectors in the declared menu are:

| Route | Variables | Clauses | Literal occurrences | Width |
|---|---:|---:|---:|---:|
| Native compact | `N` | `M` | `L` | `K` |
| Raw plus guarded short chain | `N` | `M+G` | `L+2G` | `K` |
| Raw plus full exact chain | `N` | `M+G+2A` | `L+2G+4A` | `K` |

Lean proves the native layout attains all four coordinate minima in this
menu. The Pareto selector retains ties, including the guarded chain when
all arities are at most four. Each one-bit division reference adds exactly
one variable, doubles the count, and preserves the same size order. The
decision comparison covers the same three tapes. The guarded dispatcher
uses the native fallback on preflight branches, including the edgeless
rank case.
[Lean frontier](research/long_walks/WalkNarrowFrontier.lean) · [Replay](results/long-walk-narrow-frontier-lean.json).

The audit compares all 144 completed exact and factor-two tapes. It checks
complete Python target inventories on all the fixtures and executes both
Lean witness maps through graph order three. Separate Lean guard fixtures
include signed clauses, duplicate occurrences, an empty formula and an empty
clause. Larger walk profiles compare the complete tapes and size vectors.
[Replay limits and counts](results/long-walk-narrow-frontier-lean.json).

## Direct ranks on complete spanning inputs

On a complete graph at its effective spanning threshold, there are
`q=n!/2` path witnesses for `n>=2` and `q=(n-1)!/2` cycle witnesses for
`n>=3`. The rank first fixes the cycle root to zero when applicable. It
then exchanges the first and penultimate positions so that the last
two labels are in ascending order. Mixed-radix selection of the remaining
prefix determines those last two labels. Both rank directions run in
polynomial time using list selection and factorial-size integers. The
constructor computes the count without enumerating witnesses.
[Bijections](research/long_walks/CompleteWalkRank.lean) · [Python rank](research/long_walks/complete_rank.py).

Let `w=bit_length(q-1)`. The ordinary SAT target accepts exactly the
unsigned ranks below `q`. For each zero bit `j<w` of `q-1` it emits a
clause of length `d_j=1+popcount((q-1)>>(j+1))`. The size vector
`(w,M,L,K)` uses the number, sum, and maximum of those lengths, with
`K=0` for the empty tape. Among all exact CNF targets for this source
class, `w` is the minimum variable count. With the fixed binary rank
decoder, the tape also minimizes clauses, literal occurrences and width.
The exact width-three tape adds `A=sum_j max(0,d_j-3)` determined
variables, giving `(w+A,M+3A,L+6A,min(3,K))`. When `A=0` it attains
the variable lower bound. Strict recovery adds one free bit at either
width, preserves the other three coordinates, and recovers the original
count by dividing by two. The true empty CNF attains the decision minima.
[Lean SAT proofs](research/long_walks/CompleteWalkSAT.lean).

The direct Knapsack target reads the cutoff `q-1` from its low bit to
its high bit. Begin with total weight `S=0` and capacity `C=0`. At a
zero bit, append weight `C+1` and keep `C`. At a one bit, append
`S-C` and set the capacity to the **old** `S`. Add the appended weight
to `S` at each step. The profit fields and goal are zero. Lean proves
that every weight, the capacity, and the slack `S-C` are componentwise
minimal among nonnegative capacity-only encodings of the same rank bits
with the same cutoff. With `b_w` and `b_W` the minimum positive widths
for the largest weight and capacity, the exact vector is
`(w,b_w,1,b_W,1,w*(b_w+1)+b_W+1)`. A zero-weight, zero-profit tag item
gives the strict factor-two vector by replacing `w` with `w+1` and
keeping all field widths. The information bound gives the item minima
`w` and `w+1` over all exact and strict uniform Knapsack targets,
respectively. The field minima apply to the fixed rank decoder using
capacity alone. Decision uses a true zero-item target with one-bit fields.
[Threshold proof](research/long_walks/RankThresholdWeights.lean) · [Knapsack proofs](research/long_walks/RankKnapsack.lean) · [Python compiler](research/long_walks/rank_knapsack.py).

The five-vertex complete spanning path has 60 witnesses. Its width-three
rank target emits `(7,4,10,3)`, compared with the native compact
`(35,120,255,3)` on the same input. Knapsack uses six items with weights
`(0,0,1,1,1,1)`, capacity three and 15 payload bits. The strict target
uses seven items and 17 payload bits and has 120 witnesses. The strict
tapes are count-recovery references and each has a larger variable or
item count than its exact counterpart. These are structured-input
research routes. The registered general-input routes retain the
position-row compiler.

The audit compares complete Python model inventories through order
seven, all Lean ranks through order five, sample ranks at orders six
and seven, and full output tapes at orders 12 and 24. It also checks
127 independent cutoff tapes and enumerates 767 competing capacity-only
representations. [Lean and replay receipt](results/complete-walk-rank-lean.json).

For `q=2520`, a wider rank can reduce the Knapsack payload. The exact
minimum-width capacity-only rank uses 12 items and 79 bits. Pairing each
rank with a tag in `0..12` gives an interval of 32,760 ranks. The
minimum weights in that target are three zeroes and twelve ones, with
capacity eleven. Its vector is `(15,1,1,4,1,35)`. Lean proves minimum
strict payload over every divisor greater than one in the fixed
minimum-width binary rank decoder class. Both outputs are useful,
depending on whether item count or integer payload matters. Independent
counting checks exact and factor-13 models on the complete spanning
path of order seven and cycle of order eight.
[Division proof](research/long_walks/RankKnapsackFactor.lean) · [Executable map](research/long_walks/knapsack_factor.py) · [Replay](results/complete-walk-knapsack-factor-lean.json).

### SAT and 3SAT frontiers for counts 15 times a power of two

For `q=15*2^b`, the interval uses a single four-literal clause.
A disjoint digit layout attains width two with three binary clauses.
For `b<2` its digit ranges have sizes `3,5,2^b`. For `b>=2` the
ranges have sizes `6,10,2^(b-2)`. Mixed-radix quotient and remainder
give both witness directions. The three binary clauses at `b=2` are
`(-3,-2)`, `(-7,-6)`, and `(-7,-5)`.

| Contract | Width-four SAT point | Width-two SAT and 3SAT point |
|---|---|---|
| Decision | `(0,0,0,0)` | `(0,0,0,0)` |
| Exact | `(b+4,1,4,4)` | `(b+5,3,6,2)` |
| Strict factor two | `(b+5,1,4,4)` | `(b+6,3,6,2)` |

Lean proves that every counted SAT output is weakly dominated by one
of these two points under its exact or strict contract. A width at
least four forces four occurrences, and width at most three invokes
the OR4 bounds for positive multiples of 15. The density gap gives
the extra variable in the width-three case. The strict comparison
covers every integer divisor greater than one. Its displayed minima
are attained by the two-tag codecs.

The `b=2` source adapters cover the five-vertex complete spanning
path and the six-vertex complete spanning cycle, their undirected
Hamiltonian counterparts, and six-vertex TSP at budget at least six
times its largest edge cost. Each source has 60 canonical witnesses.
The exact output has 60 and the strict output has 120. The replay
checks the complete inventories for all source fixtures, and the
general rank layout through exponent 128 without enumerating its large
witness spaces.
[Proofs](research/long_walks/RankedFifteenFrontier.lean) · [Python encoder](research/long_walks/ranked_fifteen.py) · [Replay](results/ranked-fifteen-frontier-lean.json).

### Sharp payloads using capacity and profit

The order-seven complete spanning path and order-eight complete spanning
cycle each have 2,520 witnesses. A direct compiler uses disjoint
weight-only, profit-only and free item blocks. Their parameters are
`(a,b,z,C,G)=(6,4,2,3,1)`. The feasible weight block has
`sum_{i=0}^3 binom(6,i)=42` choices, the nonempty profit block has
`2^4-1=15` choices, and the free block has four choices. Both witness
maps use the mixed-radix split of the canonical walk rank. The strict
compiler prepends an independent item of weight and profit zero.

| Contract and layout | Items | Weight bits | Profit bits | Capacity bits | Goal bits | Total integer payload |
|---|---:|---:|---:|---:|---:|---:|
| Decision | 0 | 1 | 1 | 1 | 1 | 2 |
| Exact, minimum payload | 12 | 1 | 1 | 2 | 1 | 27 |
| Strict factor two, minimum payload | 13 | 1 | 1 | 2 | 1 | 29 |
| Exact, all fields one bit | 13 | 1 | 1 | 1 | 1 | 28 |
| Strict factor two, all fields one bit | 14 | 1 | 1 | 1 | 1 | 30 |

The one-bit capacity layout uses `(4,6,3,1,1)` and
`5*63*8=2520` witnesses. It spends one additional item to narrow the
capacity field. Lean proves the two counted layouts are nondominated
under their respective count contracts, through the unrestricted item
and payload lower bounds and the all-one-bit item lower bounds. The
lower bound for strict multiplicity quantifies over every integer
factor greater than one. The two factor-two targets each have 5,040
models and recover 2,520. The true empty-item target satisfies the
minimum permitted widths for decision.

Lean derives the one-bit census from the four possible weight/profit
types. The replay compares all 4,060 profiles against an independent
Python count and enumerates eight complete target inventories.
[Lower bounds](research/long_walks/WalkKnapsackPayload.lean) · [Typed reductions](research/long_walks/CompleteWalkKnapsackPayload.lean) · [Python compiler](research/long_walks/knapsack_payload.py) · [Replay](results/complete-walk-knapsack-payload-lean.json).

## Native solving and counting

At the spanning bound, native enumeration reuses the existing tested Hamiltonian path/cycle kernels on the supplied graph, independently of source metadata. At smaller bounds, iterative simple-walk search retains all qualifying prefixes. Cycle searches choose the least vertex as root and enforce orientation at closure.

Counting splits graph components and handles complete graphs, trees and degree-two cycle components directly. For a complete component of order s, paths of length j>=2 number binomial(s,j)*j!/2; singleton paths number s. Cycles of length j>=3 number binomial(s,j)*(j-1)!/2. A tree has one path per unordered vertex pair, with BFS distance giving its vertex length; singleton pairs are included. A cycle component has s paths of each length 1..s and one cycle. Disconnected components contribute a sum.

General small components use endpoint/visited-set dynamic programming. Different path orders reaching the same state add their multiplicities. Paths count only the orientation with smaller first endpoint. Cycles fix their minimum root and divide the accumulated two orientations by two; reversal acts freely for lengths at least three. This is internal exact counting, not a reduction with a lost factor. Large/spanning hard components retain the complete search fallback to bound DP memory. These deterministic algorithms have no current competition-performance certificate.

## Boundary library and evidence

[Portable cases](fixtures/graph_structure.json) include singleton/empty graphs, signed and impossible bounds, lines, triangles, even/odd cycles, complete graphs, multiple qualifying lengths and malformed schemas. Every new primitive has a named positive fixture. All new maps in this wave are ordinary bijections; existing nonbijective variants retain their separate strict-increase and same-source exact checks.

[Tests](tests/test_walks.py) compare native model sets/counts with independent permutations on 17,410 graph/bound/kind inputs through five vertices, audit 2,200 spanning inclusions and 4,104 tiny outgoing recipe/width cases, and check raw closed counts across every density at orders two through seven. Full target truth oracles supplement native enumeration. Index encoding is audited at all orders 1..129 in both widths. Tests also cover canonical relabeling, holes in padding, repeated real vertices, source-independent Hamiltonian reuse, 128-bit bounds and 100-vertex structured counts without enumeration.

[Hashed family report](results/family_walks.json), the selected-family grid and the full-suite report provide separate finite evidence.

## Lean verification of the live and edgeless layouts

The live compiler has ordinary witness inverses for both walk relations and
all three registered row policies. The shared padding codec recovers the
length by scanning to the first sentinel. Its proof identifies exactly the
last real position tested by the reversal and closing clauses. The compact
row compiler provides a unique auxiliary extension. Lean also verifies the
clause and literal counts as the sum of the row and graph-assertion costs,
and checks the width-three bound. [Padding](research/long_walks/WalkPadding.lean) ·
[Clause semantics](research/long_walks/WalkClauseSemantics.lean) ·
[CNF proof](research/long_walks/WalkLiveCNF.lean).

For `d>=4` the raw one-hot row uses `d` variables, `1+d*(d-1)/2` clauses
and `d*d` literal occurrences. The compact row uses `2*d-3` variables,
`4*d-8` clauses and `9*d-18` occurrences. Under a fixed width cap that
admits the raw row, raw minimizes those three coordinates among the two
layouts at arities four through six. From arity seven onward both are
Pareto points when both fit. The compact row uses fewer clauses and
occurrences, and the raw row uses fewer variables. A cap of at least three
and below `d` requires compact in this menu. [Row comparison](research/long_walks/WalkOneHotCost.lean).

For a positive edgeless path domain with `n` singleton witnesses, the
unsigned index attains the variable minimum `ceil(log2(n))` over ordinary
CNF. Lean checks the signed upper-bound tape and the exact prefix codec.
The width-three output can require additional variables. [Edgeless proof](research/long_walks/WalkSingletonCNF.lean).

The replay checks 939 live signed clause tapes, including 279 complete
target inventories, and 39 complete edgeless inventories. [Kernel and replay receipt](results/long-walk-cnf-live-lean.json).

## Checked preflight certificates

The order bound proves immediate rejection when the minimum exceeds the
graph order. A checked component certificate keeps every traversed vertex
in one group, so an injective walk of the requested length cannot exist if
all groups are too small. A forest certificate assigns each edge to one
parent and gives that parent a strictly smaller depth. A deepest vertex on
a putative cycle would then need two distinct parents. All three rejection
proofs give the fixed zero-variable CNF with one
empty clause. Any unsatisfiable ordinary CNF needs at least one clause.
[Rejection proofs](research/long_walks/WalkRejection.lean).

The replay checks 348 certificates against 1,044 registered primitive
outputs, including both SAT widths. [Rejection audit](results/optimality/long-walk-rejection-lean.json).

## Verified dispatch and outgoing routes

The executable Lean preflight visits one vertex per round. It extends an
active component across an edge or starts the least unvisited vertex when the
component is complete. After at most `n` rounds, two labels agree exactly
when their vertices are connected. Every nonroot has a parent in its group
whose visit index is smaller. Each group contributes two directed incidences
per parent edge, so equality with `2*(|C|-1)` certifies that these incidences
exhaust the group's edges. The dispatcher uses these facts to choose the
constant, edgeless or live codec. It proves both witness directions for all
six LW02 encoders and supplies the compatible 3-CNF width proof.
[Components](research/long_walks/WalkComponents.lean) ·
[Forest test](research/long_walks/WalkForestCount.lean) ·
[Dispatch](research/long_walks/WalkDispatch.lean).

In Python's bitmap search, each fringe contains the vertices first reached
at the current distance from the seed. The next fringe consists of their
neighbors that are still available and outside the group. When the fringe
empties, the group is closed under adjacency. Symmetry ensures that removing
the whole group from the available mask leaves every other component intact.
This identifies the same connectivity classes as the Lean search. The
Python degree sum over a class counts the directed incidences used by the
Lean forest test.

The replay compares the Lean search with Python's bitmap frontier and an
independent queue traversal on all 76 labeled simple graphs through order four.
It checks the branch, signed clause tape, predicted dimensions and complete
small witness sets on 1,368 direct profiles. The 94 registry-matched exact
compositions include 86 ranked fallbacks. The largest Hamiltonian layouts use
smaller source fixtures in composed Lean replay. A separate Python test
encodes and decodes the triangle witness through all seven large-layout
Longest Cycle routes. The universal Lean proofs apply to the typed
reductions. The cross-language correspondence is checked by bounded replay.
[Registered route audit](results/long-walk-registered-routes-lean.json) ·
[Large-layout witness test](tests/test_formal_artifacts.py).

For edgeless order `n=2^b` and a path threshold allowing singletons, the
registered index is clause-free in both SAT modes. The size vector
`(b,0,0,0)` minimizes variables, clauses, literal occurrences and width
over all exact CNF targets for this source class. The true empty CNF
attains the decision minimum `(0,0,0,0)`. Strict uniform recovery requires
at least `ceil(log2(n))+1` variables at every positive edgeless order.
The cube with `b+1` free bits attains that lower bound at `n=2^b`, with
divisor two and a recoverable tag. The exact cube has one fewer variable and
zero clauses, so the strict cube serves as a reference. Replay checks all
254 tagged words across seven powers of two.
[Size and tag proofs](research/long_walks/WalkSparseMinimum.lean).
