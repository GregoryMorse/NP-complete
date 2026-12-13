# A single ternary clause with arbitrary private wiring

For one ternary clause, the best decision and counting graphs differ.
The following bounds allow **any finite private graph** at the specified
interface. Lean proves the [decision minima](TerminalInventory.lean)
and the [exact and strict counting minima](PackFiveMinimum.lean).
The proof covers every allowed orientation, including mixed signs.
It checks both finite exclusions inside the kernel. An [exhaustive
search](terminal.py) and a [SAT check](terminal_crosscheck.py) give
independent regression evidence.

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

## What Lean checks

[The witness enumeration](TerminalWords.lean) assigns each private
vertex one of three colors. [The inventory theorem](TerminalInventory.lean)
proves that the list of legal words is exhaustive and duplicate free.
It therefore counts actual private extensions. [The tables](TerminalTables.lean)
give the counts on all eight rows, including the orientation change
that complements the first literal for exact and strict counting.

[Relabeling](TerminalRename.lean) handles all eight forbidden words.
[Normalization](TerminalCanonical.lean) removes redundant edges and
packs arbitrary private labels into consecutive slots. It preserves
the count on every corresponding assignment and never increases cost.

For three private vertices there are 21 available edges. The
[bit mask proof](TerminalMask.lean) represents all 2,097,152 edge
subsets simultaneously. Each bit records whether its graph can
extend a given input. For each of the two canonical forbidden words,
the intersection of the seven other masks lies inside its mask.
Any graph accepting all seven must accept the eighth. Padding with
isolated vertices rules out every smaller order as well.

Every vertex of a four-vertex decision gadget must have degree at
least three, since [deleting a lower-degree vertex](TerminalDelete.lean)
would preserve the decision relation. All three ports must occur and
at least one edge must reach pin 0 or 1. The [degree sum](TerminalDegree.lean)
forces eight edges or more. At eight edges all private degrees equal
three, exactly four edges are internal and none reaches pin 2.
Consequently color 2 is available at every private vertex. At internal
degree two, at least one Boolean color is available as well. At degree
three, every color is available. [Lean checks all fifteen internal
graphs and all sixteen choices of available Boolean colors](TerminalShapes.lean).
In each case there is a coloring even on the forbidden input.
[The nine-edge theorem](TerminalNine.lean) extends this exclusion to
arbitrary numbers of private vertices by peeling low-degree vertices
and bounding the degree sum.

For uniform counts, the [cutoff theorem](TerminalFinite.lean) needs
two finite hypotheses, `CheckFour` and `CheckFive`. Deleting a
degree-zero or degree-one vertex divides all counts by three or two
respectively. A degree-two vertex in a graph of at most ten edges would
give a decision gadget of at most eight edges upon deletion. Otherwise
`3h + 4 ≤ 2e` leaves at most five private vertices. After normalization
the four-vertex case needs the singleton and exact-count exclusions.
At five vertices only graphs of minimum private degree three with at
most ten edges need checking. Normalization can lower degrees, so the
proof checks that case again after normalization. Both finite
hypotheses are discharged by the kernel proofs below.

### Four private vertices

At four vertices any private vertex with a fixed color across all
legal words could be replaced by its pin, contradicting the vertex
minimum. This rules out contact with two pins. A vertex adjacent
to pin 2 and two input ports would have no available color on some
accepted word. [Lean verifies the resulting list](PackContacts.lean)
of 28 possible sets of supplied neighbors. There are 24 choices
using any subset of the three inputs and at most one of pins 0 and
1. The other four choices use pin 2 with zero or one input.

Every such set leaves a color available on every word. Thus a private
vertex with no private neighbor could be deleted, which is impossible
at the minimum. The internal graph needs at least two of the six
possible edges. The [four-vertex checks](PackFourChecks.lean) cover
all 57 remaining internal graphs and both canonical forbidden words.

For each graph, one bit represents each of the 28⁴ = 614,656 contact
choices. [Bit indexing](PackBits.lean) and [the recurrence](PackFourSound.lean)
prove which choices have at least one or at least two extensions on
each input. Another mask bounds the number of external edges. The
[graph correspondence](PackFourMinimum.lean) proves that a graph
accepting exactly the seven required inputs has a singleton fiber on
at least one of them. Even a variable multiplier of at least two on
all seven inputs would require a fifth vertex. With exactly one
extension everywhere, at least eleven edges are necessary.

### Five private vertices

For five private vertices of degree at least three, a budget of ten
edges leaves [two possibilities](PackFiveShapes.lean). Either there
are five internal edges, five contacts and five degrees of three, or
there are six internal edges, four contacts and one degree of four
with the remaining degrees three. In each case the internal graph and
private degrees determine how many contacts each vertex needs.

Use one base-six digit per contact to choose its supplied endpoint.
[The checks](PackFiveChecks.lean) cover all subsets of the ten internal
pairs, filtering them by those two degree profiles. A bit represents
one assignment of contact endpoints. Four-contact cases ignore the
fifth digit. [The counter](PackFiveSound.lean) records at least one,
two and three extensions. The [final proof](PackFiveMinimum.lean)
finds an accepted input with at most two extensions and another with
at least three for every eligible decision graph. This rules out
every positive uniform multiplier at once. The construction with
one isolated vertex achieves divisor three at eleven edges.

### Reproduce the audit

Run `python -X utf8 -Bum np.research.color_path.verify_terminal` to
rebuild the [audit record](../../results/color-terminal-lean.json)
with both searches. The verifier uses the pinned Lean installation
and the optional Python SAT backend. It compares all 45 accepted
private words across the three graphs, including every value of the
free color. The [regression tests](../../tests/test_color_terminal.py)
also compare the running OR implementation to the exact and strict
graphs for all 48 ordered, signed clauses with three distinct variables.

## Independent finite cutoff for the Python search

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
repository root. This standalone worker limits memory to 256 MB. It takes one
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
