# Pair-local Hamiltonian arc rules for all three contracts

Fix an order $n\ge 3$ and keep the original vertex labels. An admissible rule can
only delete arcs from the bidirected source, and its output bit at each ordered
pair depends only on the source adjacency bit at that pair. The rule is
therefore specified by a fixed set of permitted arcs on the complete graph. On
another source the target is its bidirection intersected with this set.

## Decision classification

Every unordered pair belongs to a spanning undirected cycle of the complete
graph. Using that cycle alone as the input shows that a decision-correct rule
must permit at least one direction of each pair. Let $S$ be the set of unordered
pairs for which the rule permits exactly one direction.

For a fixed spanning undirected cycle, each edge in $S$ on the cycle requires
one of its two orientations. The rule accepts that cycle precisely when the
requirements all agree. It accepts both orientations precisely when the cycle
avoids $S$.

Two disjoint edges cannot both belong to $S$. Put them in a spanning order as
consecutive pairs and traverse one in its permitted direction and the other
in its forbidden direction. This cycle input loses both orientations. For
edges of $S$ that share a vertex, the permitted arcs must have opposite
incidences there. A spanning order through the two edges in succession would
otherwise disagree with one of them in each orientation. In particular, no
vertex can meet three edges of $S$.

Consequently $S$ is empty, a single edge, a two-edge path, or a triangle.
To see the last step, start with two intersecting edges $\{u,x\},\{u,y\}$.
A third edge must avoid $u$ by the degree bound and meet both edges, forcing
$\{x,y\}$. An edge meeting each of the three triangle edges must be one of
them. The two-edge path must be directed as a path, and the triangle must be
directed as a cycle. These conditions suffice. The requirements from any two
singly directed edges on a source cycle then agree, so the entire list of
requirements agrees.

Thus the pair-local decision rules are counted by
$1+2\binom n2+2n\binom{n-1}{2}+2\binom n3$. Every permitted set can be further
pruned to a decision-correct directed-triangle rule. For a fixed graph with
$m$ undirected edges, the minimum over this menu is
$2m-\max_{T\in\binom{V}{3}} |E(G[T])|$. The triangle attaining the maximum
specifies one rule in the menu. A selector that chooses the triangle from
the input has its own dependence on the source.

## Exact parsimony

An exact rule needs every spanning cycle of the complete graph to meet $S$.
A directed triangle meets every such cycle at orders three, four and five.
The three marked vertices otherwise need three distinct unmarked successors
in the cyclic order. At orders six and above, place an unmarked vertex
between every consecutive pair of marked vertices to build a cycle avoiding
all triangle edges. The same cycle avoids a single marked edge or a marked
two-edge path, by extending its vertices to a triangle. Hence exact
pair-local rules exist precisely for $3\le n\le5$.

For those orders, the exact minimum over the class uses the same triangle
menu and formula as decision. The minimum uses at most three single
directions, attained on the complete input. At order four a two-edge path
also meets every cycle, since its center has only one neighbor outside the
two edges. At orders four and five a single edge can be avoided by giving
one endpoint two other neighbors in the cycle. At order five a two-edge
path can also be avoided by taking the two other neighbors of its center.

## Strict recovery

For positive inputs a strict divisor in this class must be two. A
count-correct complete input therefore requires both orientations of every
cycle, so $S$ is empty. The resulting size vector is $(n,2m)$.
[Lean support and strict factor](SupportedArcs.lean) /
[Lean pair-local minimum](PairLocalBidirection.lean)

Lean verifies that a source-faithful pair-local rule acts by a fixed mask on simple graphs. For decision correctness, the mask must keep a direction on every pair and its singly directed arcs must have one of the four shapes. The proof extends any prescribed distinct vertex prefix to a permutation and proves that the graph of that cyclic order has only its two rooted orientations. The exact contract requires one accepted orientation per cycle and provides executable inverse witness maps. [Cycle probes](HamiltonianRing.lean) / [Decision contract](PairLocalDecision.lean) / [Exact codec](PairLocalExact.lean)

The triangle hits every tour at orders three through five. At larger orders an alternating prefix builds a ring avoiding the entire triangle containing the singly directed pairs. Both orientations survive, which excludes exact pair-local rules at those orders. The size proof gives the exact arc count $2m-e(G[T])$ and a triangle no larger than any competitor in the applicable decision or exact class. [Exact order cutoff](PairLocalTriangle.lean) / [Size proof](PairLocalSizes.lean)

| Order | Permitted sets examined | Decision rules | Exact rules | Factor-two rules | Minimum arcs on complete input, decision / exact / factor two |
| ---: | ---: | ---: | ---: | ---: | --- |
| 3 | 27 | 15 | 14 | 1 | 3 / 3 / 6 |
| 4 | 729 | 45 | 32 | 1 | 9 / 9 / 12 |
| 5 | 59,049 | 101 | 20 | 1 | 17 / 17 / 20 |
| 6 | 14,348,907 | 191 | 0 | 1 | 27 / none / 30 |

The census considers both single directions and the double direction on each
unordered pair. The decision argument excludes pairs with both directions
deleted. For each fixed set it checks both orientations of every labeled
spanning cycle. [Independent census](classify_pair_local.py)

The [focused receipt](../../results/hamiltonian-arc-support-lean.json) checks 112 Lean declarations and stores the Python census rows shown above. The triangle replay compares all 1,096 simple graphs at orders three through five, with complete directed witness sets, exact arc sizes, and 397 round trips through each inverse law. The encoder reverses the canonical source orientation in 164 of these cases. The order-six ring avoids the marked triangle and has two target orientations for one source witness.
