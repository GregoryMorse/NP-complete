# Traversal through guarded Hamiltonian tours

The local proofs apply to a directed Hamiltonian permutation of order at
least three. They use the incoming and outgoing neighbor sets of row
vertices and allow external arcs at a shared clause vertex.

- A row has two endpoints with the same predecessor and successor connector
  options. Each endpoint must use its interior neighbor. Bypassing the
  interior at one endpoint would consume both connectors and leave the other
  endpoint with only one possible cycle neighbor.
- A separator with just two candidate neighbors must use both. This also
  forces its incidence at the adjacent occurrence port.
- A visit from an occurrence's input port into its clause vertex forces the
  exit into that occurrence's output port, and conversely. In the presence
  of both guards the three possible local traversals are forward bypass,
  forward clause detour, and reverse bypass.
  [Incidence and detour proofs](GuardedRowIncidence.lean)
- Consecutive occurrences share a separator. Opposite directions would
  require two different predecessors or two different successors there.
  Every occurrence in a row therefore has the same physical orientation.
  The proof supplies the change of roles for negative literals.
  [Row orientation proof](RowOrientation.lean)
- The two endpoints attach to opposite connectors. At a closed clause,
  exactly one literal occurrence takes the detour. In an optional row
  gadget that occurrence is true. In a mandatory gadget it is the only true
  occurrence. A repeated literal still has a separate input port for each
  occurrence. [Tour decoding proofs](TourDecoding.lean)
- With mandatory unary detours, the negation of the selected bit makes both
  ports for the selected pair external. Their arcs attach to the same pair,
  and the allowed boundary crossings put the external vertices in one suffix
  of the rooted cycle. [Selector traversal proofs](SelectorTraversal.lean)
- The repeated zero literal forces the zero row to be false. The recursive
  exact-one prefix clauses characterize one selected bit and uniquely
  determine the intermediate row bits. [Selector prefix proof](SelectorPrefix.lean)

The independent replay checks all 120 rooted words on the endpoint fixture
and all 720 rooted words on each of the detour and row-orientation fixtures.
It checks both forward and reverse paths, visits to a clause vertex outside
the guarded row, and counterexamples obtained by dropping either guard.
The layout comparisons check 14 directed emitter profiles and the actual
former prefix-selector H07 outputs for K5 and K6, covering 104 endpoints, 120 separators, and
120 occurrence positions. The whole-target traversal replay compares the
assignment-by-assignment counts to independent enumeration for closed
clauses, including empty formulas, empty clauses, repeated literals, and
unused rows. The H07 replay checks the port choices and both witness maps on
complete, near-complete, and no-tour high-degree inputs. It compares all
target tours to those obtained from the source, then repeats the count
after masking arcs and contracting the forced prefix.

Run the focused verification with
`python -B -m np.research.hamiltonian_guarded_ports.verify`.
[Source-hashed receipt](../../results/hamiltonian-guarded-row-lean.json)

## Exact guarded H07

The construction selects a pair `u < v` of neighbors of the anchor.
In every rooted target tour the guarded rows are traversed in order between
their consecutive connectors. The left/right orientation of each row gives
its bit. The endpoints attach to opposite connectors, every interior
separator forces the neighboring occurrence ports, and the last separator
forces the final step to the exiting endpoint. A two-vertex row directly
joins its endpoints. At every base clause the sole clause visit corresponds
to its unique true literal occurrence.

The base clauses force the zero bit to be false and exactly one pair bit
to be true. They fix all the prefix bits. The two unary ports of every
false pair are consumed inside that pair's row. For the true pair, its
entry port leaves the terminal for `u` and its exit port returns from
`v` to the root. The external vertices form a single suffix between those
ports, so their order is a Hamiltonian path in the source with its anchor
deleted. Adding the anchor restores a cycle, and `u < v` selects one of
its two directions at the anchor.

Conversely, an undirected source cycle fixes `u`, `v`, and the ordered
external path. The pair fixes every bit. Its row directions, the mandatory
detours, the connector chain, and the external path fix the entire target
tour. The two constructions are inverse and preserve raw counts. Lean
verifies the incidence, clause, and prefix inferences, and shows that
pointwise successor choices determine a rooted tour. Assembling
the whole witness equivalence and proving the emitter's labeling and
adjacency refinement in Lean remain open, as do the whole H03 and H06
refinements.

## Arc deletion within the fixed H07 selector

The zero row supports exactly one orientation over all `p = binom(d, 2)`
selections. It has four occurrences, with one true negative occurrence.
Of its 22 directed consecutive-row arcs, the supported path uses 12.
Six detour arcs at its three false occurrences and two connector arcs at
the unused endpoints are also unused. This gives an exact-count candidate
with the same `n+24p-3` vertices and `2(m-d)+51p-24` arcs, saving 18
arcs for every `d >= 4`.

Consider masks on the selector's arcs that depend only on `d` and must
preserve the count for every source graph of minimum degree `d`. The
complete graph on `d+1` vertices realizes every selected pair. Every
choice bit and every nonconstant prefix bit takes both values there.
Consequently each other row uses each of its allowed consecutive,
detour, and connector arcs across the family of tours. All four external
attachment arcs for each pair also occur. Each ordered external adjacency
can occur between internal path vertices by choosing the endpoints among
the remaining neighbors, of which there are at least two. Deleting any arc
used by one of these tours strictly reduces the count on that complete
graph since a subgraph can only lose tours. This last inference is the
existing Lean theorem `same_count_forces_support`.
[Arc support proof](../hamiltonian_edge_support/SupportedArcs.lean)

The 18 zero-row deletions
exhaust this class of uniform exact masks. The focused replay checks the
arc support on K5 and K6. The candidate is separate from the registered
emitter, and the class bound is a mathematical argument at this stage.

## Contracting the forced prefix

After the arc deletions, every rooted tour begins with the fixed reverse
zero-row path and its single clause detour, followed by its exit connector.
Remove those 16 vertices and reattach the connector's two outgoing arcs
to the root. Each contracted tour expands by restoring the same prefix at
the root, so the two maps are inverse. The contracted graph removes
16 additional arcs and has `n+24p-19` vertices and `2(m-d)+51p-40` arcs.
Equivalently, emit a binary final exact-one constraint and omit the zero
row and its forcing clause. This candidate saves 16 vertices and 34 arcs
against the registered construction and improves both size measures over
the mask alone. Its optimality among constructions that can delete vertices
or emit a different gadget remains open.

## Selecting a pair without prefix rows

The terminal and negative unary ports can enforce the selection by
themselves. Give each pair its own row with just the two negative unary
occurrences for its entry and exit. Give the terminal outgoing arcs only
to the entry ports. A true row bit leaves both ports outside its row, so
its entry port must take its predecessor from the terminal. A false row
bit consumes both ports in its row, so its entry port has a row
predecessor. The terminal must have a successor and can have only one.
Therefore exactly one bit is true. Its exit supplies the unique return
to the root. The remaining witness argument uses the same external
suffix and undirected orientation rule as H07 above.
[Terminal uniqueness proof](SelectorTraversal.lean)

The new layout has `p` rows, `2p` occurrences, `2p` unary clauses and
`p-1` connectors. Each row has eight vertices and 16 internal arcs,
including its four detour arcs. The root and connector chain add `4p`
arcs. The graph on nonanchor vertices adds `2(m-d)` arcs, and the
external ports add four arcs per pair. Its size is
`(n+11p, 2(m-d)+24p)`, saving `13p-3` vertices and `27p-6` arcs over
the former high-degree H07 construction. Complete sources realize
both orientations of every row and use every arc. In the degree-uniform
class that masks selector arcs and retains the nonanchor graph, no
selector arc can be omitted while preserving the exact count. The size
of other selector templates remains open.

The replay enumerates every labeled minimum-degree-four-or-higher
source through order six, plus a false high-degree source. It compares
each complete target tour set with the encoding of every canonical
source tour. The H07 registry dispatches to this emitter at minimum degree at least four.

## Lean verification of the compact emitter

The Lean label map and its inverse cover every output label. They match
the Python offsets for row slots, entry and exit ports, connectors and
the vertices outside the anchor. The arc list has 24 arcs per pair and
keeps both orientations of every source edge away from the anchor. For
a duplicate-free source edge list ordered within each edge, Lean proves
that the output has no repeated arcs or loops. The target order is
`n+11p` and the arc count is `2(m-d)+24p`.
[Label map](SelectorLabels.lean) · [Arc emitter](SelectorGraph.lean) ·
[Source edges and sizes](SelectorSource.lean)

The emitted adjacency has exact incoming and outgoing neighbor sets at
every row slot, connector and unary port. The two mandatory occurrence
shapes then give the actual tour theorem `emitted_tour_selects_one_pair`.
It proves that both ports of exactly one pair use the reserved exterior
arcs, with every other pair's ports used internally.
[Incidence tables](SelectorIncidence.lean) · [Occurrence shapes](SelectorShapes.lean) ·
[Tour theorem](SelectorTourPorts.lean)

The cross-language replay checks the complete labeled output of 80
graphs with 12,846 arcs, including two lower-degree layout cases and a
high-degree graph without a tour. The compact emitter takes the original
edge list and a supplied anchor. It computes the neighbor list and
enumerates each increasing pair exactly once. Lean proves validity,
completeness and uniqueness of the computed table and its length
`p = d(d-1)/2` for the normalized edge list. The labeled replay compares
the graph after this enumeration.
[Pair enumeration and source emitter](SelectorRoster.lean)

## Decoding a compact target tour

The selected ports and the nonanchor vertices occupy one contiguous
suffix in every rooted target tour. It starts immediately after the
terminal and exits only into the root. Lean counts the nonanchor
positions in that suffix and proves that the selected entry has
position `11p-1`, the nonanchor permutation occupies positions
`11p` through `11p+k-1`, and the selected exit is last. Here
`k=n-1`. The two executable projections read the selected pair and
the packed vertex at each of those positions. Their specifications
agree with the typed path decoder.
[Suffix and boundaries](SelectorSuffix.lean) · [Position count](SelectorPathPositions.lean) ·
[Path decoder](SelectorPathDecode.lean)

The decoded path has the endpoints of its selected pair and visits
each nonanchor vertex exactly once. Every path step restores an edge
of the input graph. When the supplied pairs are valid ordered
neighbors of the anchor, inserting the anchor produces a rooted
source cycle in the selected orientation. Lean proves both inverse
laws for this source-side conversion when the pair table contains
each valid pair exactly once.
[Source cycle](SelectorSourceCycle.lean) · [Source-side witness equivalence](SelectorSourceWitnesses.lean)

The executable projections match Python on 151 target tours with
734 nonanchor positions. The replay covers all tours on the four
complete sources from order three through six and a tour from each
other satisfiable labeled source in the layout inventory. Two
malformed words exercise the invalid-role cases.

## Exact witness equivalence

The encoder builds the row blocks in order and uses the selected pair
to place the two ports around the nonanchor path. Lean proves that the
result starts at the root, visits every target vertex exactly once and
follows the emitted arcs, including the final return to the root.
Decoding that word recovers the source path. In the reverse direction,
the decoded path determines the successor of every vertex, so encoding
it recovers the original target tour.
[Walk and target word](SelectorTargetWord.lean) · [Executable encoder](SelectorEncode.lean) ·
[Forced row successors](SelectorRowSuccessors.lean) · [Both inverse laws](SelectorBijection.lean)

`rosterWitnesses` composes the inverse maps for input order at least
three. Its source witnesses are cycles rooted at the supplied anchor
with the first incident neighbor smaller than the last. Its target
witnesses are directed tours rooted at the emitted root, so the counts
agree with divisor one. The executable encoder matches all 13,337
labels of the same 151 independently enumerated Python tours.
[End-to-end proof](SelectorRoster.lean) ·
[Verification receipt](../../results/hamiltonian-guarded-row-lean.json)

The Python replay exercises the registered H07 branch on the high-degree
fixtures. Optimality across other selector templates remains open.


## Size comparisons

For the fixed compact emitter, increasing the anchor degree from `d` to
`d+1` adds `11d` vertices and `24d-2` arcs. Lean uses the pair-count
recurrence to prove simultaneous minima at any minimum-degree anchor.
It also proves that the factor-two bidirected alternative is strictly
smaller in both dimensions for `d>=4`. Its target has `n` vertices and
`2m` arcs. [Scope and proof](SelectorSizes.lean)


## Registered dispatch and public witnesses

The reusable cycle normalization rotates to any anchor and selects the
orientation whose first neighbor is smaller than its last. Lean proves
that moving from one canonical root to another and back recovers the full
witness. This connects the local selector codec to the usual vertex-zero
orientation of the registered undirected cycle problem and the rooted
directed target relation. [Cycle normalization](CycleRooting.lean)

The total typed dispatcher reuses the established empty and low-degree
branches. For a high-degree normalized input, it selects the compact
emitter at the minimum-degree anchor, breaking ties by label. Its ordinary
witness maps prove equal counts for all branches. The arc formula counts
the arcs in the public adjacency and the anchor proof gives a simultaneous
size minimum within the fixed layout. Wider gadget classes and whole-route
optimality remain open.
[Witnesses and compiler](H07Complete.lean) · [Branch, sizes and minimum](H07Selection.lean)

The focused replay matches Python's chosen anchors and all 12,770 arcs
on 92 complete graph outputs, including 30 nonzero anchors. It also checks
435 public cycle round trips through every anchor on complete graphs of
orders three through six, including 205 direction reversals.
[Verification receipt](../../results/hamiltonian-guarded-row-lean.json)
