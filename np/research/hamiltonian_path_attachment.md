# Hamiltonian Path to Cycle with fixed root attachments

Consider a simple graph on indexed vertices. The chosen format retains the
entire original graph, shifts its labels by one, and adds a single vertex
at label zero. For a fixed order and directedness, the edges incident to
zero are independent of the source edges. The undirected format uses one
neighbor set. The directed format has separate outgoing and incoming masks.

Root a target cycle at zero, remove zero, and decrement the other labels.
The resulting source path has the same internal steps. Its first vertex
must be in the outgoing mask and its last must be in the incoming mask.
Conversely, prefixing zero to the shifted path is a cycle exactly under
those endpoint conditions. For undirected witnesses the canonical test
compares the two neighbors of zero. It is the same comparison as the
source path's first and last labels. Thus each accepted target cycle maps
bijectively to the subset of source paths admitted by the masks.

For every directed label (v), take a directed chain with (v) first.
Its only Hamiltonian path starts at (v), so decision equivalence forces
the arc from zero to the shifted (v). Taking a chain with (v) last
forces the reverse arc. These probes also cover the one-vertex directed
source, where both arcs are required. For every undirected label (v),
take an undirected chain with (v) at one end. Its one canonical path
uses (v) as an endpoint, so the edge incident to zero is required.
All root attachments must therefore be present even for decision
equivalence across graphs of a fixed order.

| Source | Exact output dimensions \(N,M\) | Witness factor |
|---|---|---|
| Directed, \(n\ge1\) | \((n+1,m+2n)\) | 1 |
| Undirected, \(n\ge2\) | \((n+1,m+n)\) | 1 |
| Directed, \(n=0\) | \((2,2)\) | 1 |
| Undirected, \(n<2\) | \((3,3)\) | 1 |

The registered universal vertex attains both large-case dimensions in the
fixed-attachment class. A positive source in that class has as many target
cycles as source paths. The cut injection also rules out a strict positive
uniform factor for **input-dependent** masks in the same one-root
retained-graph format. An input-dependent mask can still preserve the exact
count while omitting edges for endpoints that never occur.

In the tiny cases the empty path and one-vertex path each have one witness.
A simple directed cycle needs at least two vertices and two arcs. A simple
undirected cycle needs at least three vertices and three edges. The
constant digon and triangle attain those lower bounds, each with one
canonical cycle. At the minimum directed dimensions a digon has one
canonical witness. At the minimum undirected dimensions a triangle has
one. Strict expansion would require a larger target in these cases.

The universal reference replay checks 5,266 source graphs and both witness inverses.
The independent mask replay checks 4,236 graph-and-mask profiles and
includes 744 positive strict decreases. It tests every mask through three
source vertices and confirms that only the full masks preserve decision
for every graph in each eligible class. The arbitrary-order proof above
supplies the size exclusion. The typed proof checks both witness maps,
the general size formulas, fixed-mask necessity and the strict-factor
exclusion. Its standalone replay covers 90 profiles and both sides of
47,676 candidate-order checks. Current admission follows the canonical
receipt. [Implementation](../rubin.py) · [Tests](../tests/test_rubin.py) ·
[Lean proof](../formal/NPFormal/Hamiltonian/PathCycleProbes.lean).

## Detected endpoints

For an input-dependent start mask \(S\) and end mask \(E\), Lean counts
the directed arcs as \(m+|S|+|E|\). With a common undirected neighbor mask,
the count is \(m+|S|\). The registered endpoint-sensitive construction preserves every
path and has the same vertex count as the universal reference.
It never adds more edges. Its tiny targets are the same digon and triangle.

On a positive directed source where both endpoint tests detect a vertex,
the tests force one outgoing and one incoming root arc. Any mask admitting
a path needs at least those two incidences. On a positive undirected
source with two leaves, their two root edges attain the corresponding
minimum. These claims compare one-root masks on that source graph.
Replay matches all 90 graph profiles in each layout and finds smaller
targets in 57 profiles, including 37 with a source path.
[Selected sizes and dominance](../formal/NPFormal/Hamiltonian/PathCycleSelector.lean) ·
[Registered constructor](../rubin.py).
