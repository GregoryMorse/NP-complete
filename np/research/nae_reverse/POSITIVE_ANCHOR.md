# Minimum size of a positive NAE phase anchor

A phase anchor is a list of simple positive NAE triples with exactly
two assignments on its declared labels, related by global
complementation. Require that the anchor force two distinct designated
labels to opposite colors. The registered header on five labels, with
the nine triples of a complete five-vertex 3-uniform hypergraph except
one, attains the simultaneous minimum of **five labels and nine
triples**, over all finite private-label budgets in this class.
Identifying one label with an arbitrary retained input costs four new
labels and gives a unique extension for each value of that input.

The kernel-checked components cover the five-label minimum, the
necessity of all nine fixed-layout rows, the complete witness
description of the header, and the general lower bound of one triple
per label. The remaining small-size cases for the arbitrary-label
triple minimum have the proof below and a separate exact search replay.

## Label minimum and the single-flip bound

On at most four labels, color both designated labels true and all
others false. Both colors then occupy at most two labels, so every
simple positive triple passes. This disproves the required inequality
for any such header.

Let $A$ and $B$ be the two color classes of an admitted assignment.
Every triple has exactly one minority-color vertex. Flipping that
vertex and no other makes the triple monochromatic. Flipping any
different vertex cannot do this. If there are at least two labels,
each single-vertex flip differs from both admitted assignments.
Thus each declared vertex must be the minority of at least one triple.
It follows that there are at least $|A|+|B|$ triples. Each class must
have at least two labels, since an opposite class of size one can
supply no same-color pair to a witness for a single flip.

Only sizes five through eight can now challenge the nine-triple
bound. Put $p=|A|\le q=|B|$. An $A$-type edge has one vertex in
$A$ and a pair in $B$. A $B$-type edge has one vertex in $B$ and a
pair in $A$. For $(i,j)\in A\times B$ a swap flips exactly $i$ and
$j$. An $A$-type edge with minority vertex $i$ rejects the swaps in
row $i$ whose column is outside its $B$ pair. A $B$-type edge with
minority vertex $j$ rejects the swaps in column $j$ whose row is
outside its $A$ pair. Every swap in the cases below differs from
both admitted words.

## Small-size cases

**Two vertices on the smaller side.** At least $q$ triples are
$B$-type by the single-flip bound. Flip one of the two vertices of
$A$ and let $Y\subseteq B$ denote the vertices flipped in $B$.
Every $B$-type triple already sees both colors in $A$. For the
$A$-type triples at the flipped vertex, $Y$ must meet each of their
$B$ pairs. For those at the unflipped vertex, $Y$ must avoid containing
any of their pairs. The two collections need at least six pairs in
total for this condition to be impossible. To prove this, exchange
the two collections and complement $Y$ if needed so that the
collection to hit has at most two pairs. With zero pairs take $Y$
empty. With one pair, or two intersecting pairs, a single vertex
suffices. For two disjoint pairs, four candidate choices of $Y$
pick one vertex from each. The other collection has at most three
pairs, and can forbid at most three of those choices. Hence this case
requires at least $q+6\ge9$ triples.

**A three-by-three split.** There are nine swaps, and each
eligible triple rejects exactly one swap. At least nine triples
are necessary.

**A three-by-five split.** There are fifteen swaps. Each $A$-type
triple rejects three, and each $B$-type triple rejects one.
At least five triples are $B$-type by the single-vertex flips. With
at most eight triples the total number of swap rejections, even
counting repetitions, is at most $3(8-5)+5=14$.

**A three-by-four split.** Consider the four single flips on $B$
and the twelve swaps. Each $A$-type triple rejects two swaps and no
single flip in this list. Each $B$-type triple rejects one swap and
its minority vertex's single flip. Thus a cover by eight triples
would reject each of the sixteen tested words exactly once. It
would have one $B$-type edge for each $B$ vertex and four $A$-type
edges. Each $A$ vertex needs an edge by its own single flip, so
the three rows of the swap grid have respectively two, one and one
$A$-type edges. Let $i_0$ denote the first row. No $B$-type edge
rejects a swap in that row. Every $B$-type edge therefore uses
$i_0$ in its $A$ pair.

The two $B$ pairs at $i_0$ partition $B$, because their complementary
rejection pairs partition its four cells. Flip $i_0$ and exactly two
vertices of $B$, choosing one from each of these pairs. Exclude the
two $B$ pairs belonging to the other two $A$-type edges, leaving at
least two of the four choices. Both edges at $i_0$ see a flipped
vertex of $B$. The other $A$-type edges see an unflipped vertex of
$B$. Every $B$-type edge has both colors at its $A$ pair. Consequently
this new assignment satisfies all eight edges, a contradiction.

**A four-by-four split.** Exactly one edge per minority vertex
would be needed for eight edges. Those edges cover the sixteen
swaps, each rejecting exactly two. Mark the swap cells rejected
by $A$-type edges. Each row has two marks and each column has two,
since the other two cells in that column are covered by its
$B$-type edge. The pair of marked rows in a column is that
$B$-type edge's $A$ pair. The pair of unmarked columns in a row
is that $A$-type edge's $B$ pair. The four pairs on each side form
a loopless 2-regular multigraph on four vertices. Such a multigraph
has no odd cycle. A triangle would use all degrees of three
vertices and leave the fourth with no possible incident edge.
Choose a proper two-coloring of each multigraph. Every triple has
a mixed majority pair under the combined coloring. This is a new
satisfying assignment because each original class now has both
colors.

These cases exhaust $5\le p+q\le8$ and $2\le p\le q$. The
nine-row header attains both bounds. Its witnesses give the
$2+3$ partition with the omitted triple as the size-three class.
This result concerns a uniquely phased header in isolation.
Compilers can exploit equalities already forced by the surrounding
formula, and guards with more than two full assignments have a
different counting contract.

The search verifier checks the complete simple positive row library
on each smaller declared universe after permuting the two colors
into canonical positions. At most eight rows suffice only if one
can select a mandatory edge per minority vertex and cover every
remaining false coloring using the remaining edge budget.
[Exact replay](verify_anchor_minimum.py). For related terminology
and known non-2-colorability bounds see
[On the construction of non-2-colorable uniform hypergraphs](https://arxiv.org/abs/1308.5766).
