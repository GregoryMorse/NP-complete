# Exact Hamiltonian Path to Cycle with local endpoint masks

The fixed-mask theorem forces a universal root if the attachments must
work for every graph of the same order. An input-dependent policy can
omit root edges for impossible endpoints.
[Fixed-mask theorem](hamiltonian_path_attachment.md).

In a nonempty directed graph, a vertex with no incoming arc must start
every Hamiltonian path, since every other position has a predecessor.
If at least one such vertex exists, use only the zero-indegree vertices
as candidates for root out-neighbors. Otherwise keep every candidate.
Apply the corresponding zero-outdegree rule to root in-neighbors.
If either zero-degree set has multiple vertices, the same argument
rules out all source paths. The mask policy needs no separate case
for that situation.

An undirected leaf can only be an endpoint of a Hamiltonian path,
since an interior vertex requires two distinct neighbors. When there
are exactly two leaves, use them as the root's two neighbors. Otherwise
retain the universal root. The source path's endpoint orientation
comparison is unchanged by the shift of one in its labels.

Let \(I\) and \(O\) be the directed counts of zero-indegree and
zero-outdegree vertices, respectively. For the nonconstant directed
branch the destination order is \(n+1\) and arc count is
\[
 m + (I \text{ if } I>0 \text{ else } n)
   + (O \text{ if } O>0 \text{ else } n).
\]
For undirected instances with \(n\ge2\), the destination order is
\(n+1\), with \(m+2\) edges when there are exactly two leaves and
\(m+n\) otherwise. The tiny digon and triangle follow the registered
boundary convention.

Prefixing the root preserves every source witness by the endpoint
conditions. Cutting the root recovers this witness from every target
cycle. Both maps are inverses with the same canonical conventions.
The policy therefore preserves exact counts and never increases
either size coordinate relative to the universal-root map. A
four-vertex directed chain goes from 11 target arcs to five. A
five-vertex undirected chain goes from nine target edges to six.
On a positive directed instance with both endpoints forced, one arc
in each direction at the root is necessary. On a positive undirected
instance with two leaves, the root needs two distinct neighbors.
These branches attain the minimum number of root incidences within
the one-root retained-graph format.

Run `python -m np.research.verify_path_masks` for complete small
graph replay. This is an unregistered Python candidate with a written
witness argument. Lean refinement of the input-dependent selector and
optimality among alternative policies remain open. [Evidence](path_masks_verification.json).
