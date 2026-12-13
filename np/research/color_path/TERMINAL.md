# A single ternary clause with arbitrary private wiring

For one ternary clause, the best decision and counting graphs differ.
The following bounds allow **any finite private graph** at the specified
interface. The proof combines a size cutoff with a [finite Python
search](terminal.py). This extension of the [running OR result](README.md)
has yet to be verified in Lean.

| Contract | Minimum private vertices | Minimum edges | Extensions on accepted rows |
|---|---:|---:|---|
| Decision | 4 | 9 | 1 to 5 in the example |
| Exact | 4 | 11 | 1 |
| Strict uniform division | 5 | 11 | 3 in the example |

A single construction attains both entries in each row. When minimizing
vertices, allow arbitrarily many edges. When minimizing edges, allow
arbitrarily many vertices.

## Interface

The graph has three fixed pins colored 0, 1, 2 and three distinct input
ports each supplied a color in {0,1}. Each input can have either polarity.
Every private vertex initially admits all three colors. Each edge requires
its endpoints to differ. Costs exclude the supply of pins and Boolean
ports and include every edge used to test the clause. There is one port
per variable. In particular, a second port for a complementary literal
is unavailable. There is no separate output. A true clause must have
an extension and a false clause must have none. In the counting cases
all seven accepted inputs must have the same number of extensions.

Permuting inputs and exchanging colors 0 and 1 reduces the forbidden
word to 000 or 001. Edges between supplied vertices cannot help. Edges
that fail on some accepted word are impossible, and any remaining ones
also hold on the forbidden word. Parallel edges can be discarded.

## Finite cutoff

Take a graph solving the decision problem. Keep an inclusion-minimal
set of edges still excluding the forbidden word. This preserves the
other seven inputs because deleting edges only adds colorings. Discard
isolated private vertices and call the remaining graph the core. It
can have different multiplicities from the original graph.

1. The private subgraph is connected. With the supplied colors fixed,
   private components extend independently. A single component already
   excludes the forbidden word.
2. Every port must occur. Flipping a missing bit would leave the
   forbidden word impossible. At least one edge must reach pin 0 or 1,
   since otherwise swapping those colors would preserve the relation
   and also forbid the complementary input.
3. Every private vertex has degree at least three. A vertex of smaller
   degree can always be colored after its neighbors. Its incident edges
   would be unnecessary to the obstruction.
4. At any private vertex there is at most one supplied neighbor of each
   color on the forbidden word. Repeated colors would give redundant
   edges there. Having all three colors would already exclude the word
   at one vertex. One such neighbor would have to be pin 2, leaving at
   most two of the three necessary ports. Thus each private vertex
   has at most two supplied neighbors.

With h private vertices, e edges and b edges to supplied vertices, the
private degree sum gives `2e ≥ 3h + b ≥ 3h + 4`. For h ≥ 6 this implies
e ≥ 11. For h = 5 only e ≤ 10 can improve an edge bound. For h ≤ 4
we exhaust all core sizes through `h(h−1)/2 + 2h`, which also covers
the vertex objective independently of the edge objective. A graph with
no private vertices cannot exclude just one word.

## Replaying the search

Run `python -X utf8 -Bum np.research.color_path.terminal` from the
repository root. The worker limits memory to 256 MB. It takes one
internal graph from each orbit under permutations of private vertices,
then tries all permitted contacts to the supplied vertices. It counts
proper private words by intersecting bit sets for each edge. The upper
bounds are checked separately by ordinary Cartesian enumeration.

| Private order | Examined for 000 | Examined for 001 | Decision hits for 000 | Decision hits for 001 |
|---|---:|---:|---:|---:|
| 1 | 0 | 0 | 0 | 0 |
| 2 | 0 | 4 | 0 | 0 |
| 3 | 174 | 830 | 0 | 0 |
| 4 | 27,294 | 98,406 | 36 | 88 |
| 5, up to 10 edges | 1,446 | 1,802 | 246 | 36 |

The filters are necessary conditions. Hits can still include different
presentations of the same graph. All hits cost at least nine edges.
Every four-vertex hit has an accepted input with exactly one extension.
If the original graph has just four private vertices, the core already
uses them all. Restoring edges can only decrease this count, and the
input must remain accepted. Thus strict uniformity requires at least
five private vertices.

No enumerated hit is uniform. To exclude **all** uniform graphs with
at most ten edges we must also check graphs obtained by restoring
edges to a core. At most one edge can be restored. For the nine-edge
hits we tested all 2,604 possible single-edge additions on existing
vertices with at least one private endpoint. None gives a uniform
positive count. Extra isolated vertices simply multiply the counts
by three per vertex. A single edge reaching a new vertex gives two
choices for it per existing coloring, or six choices for two new
endpoints. These factors preserve nonuniformity. This proves the
eleven-edge bound for both counting contracts.

## Attainment

Number pins 0 through 2, ports 3 through 5, and private vertices
starting at 6. The decision graph has edges
`67 68 79 06 37 48 18 59 19` where each pair names one edge.
For inputs from 000 through 111 its multiplicities are
`0 1 1 4 1 2 3 5`. It cannot support fixed-divisor recovery.

The exact graph has edges `67 68 79 06 37 48 18 09 59 46 39`.
This is the two-update construction with port 5 complemented, so
the forbidden port word is 001. Every other port word has exactly
one extension. An isolated fifth private vertex multiplies the count
by three with no further edges. The tests refer to the private
gadget alone. Combining several clauses may constrain which port
orientations can be shared across the formula.

## Independent SAT cross-check

With the optional `python-sat` package and its CaDiCaL 1.9.5 backend,
run `python -X utf8 -Bum np.research.color_path.terminal_crosscheck`.
The [second search](terminal_crosscheck.py) introduces a Boolean variable
for each possible edge and another for each possible extension on an
accepted input. It uses no restrictions on internal shape or external
contacts for the three- and four-vertex exclusions.

For both forbidden words, the following searches return UNSAT.

- Three private vertices, any edge budget, decision.
- Four private vertices, at most eight edges, decision.
- Four private vertices, any edge budget, at least two extensions on
  every accepted word, even if the counts may vary.
- Four private vertices, at most ten edges, exact.

For five private vertices, only the minimum degree of three and the
ten-edge budget are imposed in addition to the decision relation.
The solver finds 27 graphs for 000 and 15 for 001 up to private vertex
renaming, covering 3,240 and 1,800 labeled graphs respectively. Direct
enumeration finds unequal counts on the accepted words of each one.
These are independent checks of the finite exclusions. The cutoff and
the treatment of extra edges above still matter.
