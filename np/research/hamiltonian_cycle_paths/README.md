# Hamiltonian cycle to path

`K25-dhc-dhp` and `K25-dhc-st` use the same graph. For a directed source
with at least two vertices, redirect every arc into vertex zero to a fresh
vertex with label `n`. The two exposed ports are forced by the labeled
graph. Every spanning path starts at zero because it has no incoming arc
and ends at `n` because it has no outgoing arc. Append `n` to encode
a rooted cycle and remove it to decode the path. With fewer than two
source vertices both variants emit the edgeless two-vertex graph.
[Path bijection](DirectedCyclePaths.lean) · [Fixed endpoints](FixedCyclePaths.lean)

The reusable permutation codec derives append-last and remove-last from
the existing add-first and remove-first maps by reflecting positions and
labels. The arc tape preserves simplicity and its length. It is exactly
the adjacency of the graph used by both path relations.
[Permutation codec](LastPermutation.lean) · [Arc tape](SplitArcTape.lean)

## Composition with H07

The two registered directed-path compositions from undirected Hamiltonian cycle
have ordinary witness bijections in the typed public models. The source
shape can enter any H07 branch. The path suffix adds one vertex and keeps
the intermediate arc count, except that an empty intermediate target
produces the edgeless two-vertex control. The fixed endpoints are zero and
the last label. For the compact high-degree selector the composed counts
are `n+11p+1` vertices and `2(m-d)+24p` arcs, with `p=d(d-1)/2`.
The minimum-degree anchor minimizes both dimensions within the class
using this selector and this suffix. [Composition and size](H07DirectedPaths.lean)

## Uniform masks on the split arcs

Fix the split labels and one mask on ordered source pairs at each input
order. Use this same mask for all loopless directed inputs of that order.
For each potential arc there is a directed spanning ring that uses it.
On that ring each vertex has exactly one outgoing choice. If the mask
preserves existence of a target path for every input, the probe forces
the selected arc to be retained. Thus every such decision mask leaves the
entire split adjacency unchanged. The same bound applies to exact masks.
The class also cannot give a strict count multiplier on positive inputs.
Instance-dependent arc deletion and changes to the layout are outside this
comparison. [Uniform-mask proof](CycleSplitMask.lean)

## Replay

Run `python -B -m np.research.hamiltonian_cycle_paths.verify` from the
repository root. The audit checks the Lean declarations from source
and compares the emitted graphs and witness semantics against the registered
Python constructions. [Directed receipt](../../results/hamiltonian-directed-paths-lean.json) · [Undirected receipt](../../results/hamiltonian-undirected-paths-lean.json)

The audit checks 65 Lean declarations and matches 74 primitive targets and
17 H07 route targets, including their labeled arcs and endpoints. The word
codec passes 153 Lean round trips. Both Python path relations are checked
exhaustively on all 4,166 directed graphs through order four, covering
1,553 cycle witnesses and 2,956 false source graphs. Each H07 route also
round-trips the same 54 source cycles.

The undirected replay compares 74 primitive output graphs and 17 H07
output graphs with Lean, including 1,650 edges and the longest-path
thresholds. It exhaustively compares both witness sets on the 74 primitive
inputs, covering 48 cycle witnesses and 55 false inputs. Both composed
codecs round-trip all 54 source cycles in their shared H07 fixtures.

## One-leaf undirected path

The registered undirected emitter splits each vertex into three ports. It cuts
the edge from port 0 to port 1 of the root triple and attaches a fresh leaf at
0. Vertex 1 has only neighbor 2 after the cut. For a directed source with
`n ≥ 2` and `m` arcs the output has `3n+1` vertices and `2n+m` edges.
The `2n` internal edges and `m` crossing edges have distinct endpoint
patterns. The deleted internal edge and added pendant edge cancel in the
edge count. Smaller inputs emit the edgeless two-vertex graph.
[Typed graph and witness codec](DirectedUndirectedPaths.lean) · [Edge count in Lean](OneLeafEdgeCounts.lean)

The canonical path starts at 1 and ends at the leaf. Its predecessor is
0. Rotate the expanded rooted cycle past its seam, then append the leaf to
encode. Remove the leaf and rotate 0 back to the front to decode. The
proof uses forced endpoints and the split-graph contraction. For a uniform
construction on all directed source graphs that cuts this fixed seam and
optionally adds the designated leaf, one leaf is necessary even for
decision preservation. The leafless map sends the no-instance with arcs
`0→1, 1→0, 2→0` to a graph with spanning path
`(1,2,3,4,5,0,8,7,6)`. Other templates and instance-specific rules remain
outside the lower bound. [Endpoint proof](OneLeafCyclePath.lean) · [Uniform lower bound](UniformLeafMinimum.lean)

Both registered H07 compositions to undirected Hamiltonian path and
longest path inherit ordinary witness bijections. For intermediate
directed-cycle size `(N,M)` with `N ≥ 2`, the shared undirected graph has
size `(3N+1, 2N+M)`. On the compact high-degree H07 branch that becomes
`(3n+33p+1, 2n+2(m-d)+46p)`. Lean proves that the minimum-degree anchor
minimizes both coordinates over anchors of this layout. The longest-path threshold is the order of
this graph, so every accepted simple path spans it and carries the same
vertex word. The signed threshold uses `1 + bit_length(k)` bits.
For reductions that keep the graph and choose one threshold for each
order of at least two, Lean forces that threshold. A path on all but
one vertex with the remaining vertex isolated defeats every lower
threshold. A spanning chain defeats every higher threshold.
[Threshold equivalence](SpanningLongestPath.lean) · [Threshold lower bound](SpanningThresholdMinimum.lean) · [Typed compositions](H07UndirectedPaths.lean)
