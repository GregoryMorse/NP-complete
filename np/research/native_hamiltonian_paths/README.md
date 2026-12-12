# Native Hamiltonian path routes

The registered path-to-cycle reductions attach a fresh vertex to the
eligible endpoints. The replay compares them with Rubin's universal
attachment. Both preserve the canonical witness
count, including the empty directed path and the empty or singleton
undirected path. The typed prefix lets both versions feed the same verified
suffixes. [Prefix and witnesses](NativePathPrefix.lean) · [Route witnesses](NativePathRoutes.lean)

## Exact sizes

Write `n,m` for the source order and edge count, and `N,M` for the
intermediate cycle graph. The directed prefix gives `(2,2)` at `n=0`.
Otherwise the registered size is `(n+1,m+S+T)`, where `S` is the number of zero-indegree
vertices, or `n` if there are none. `T` is defined using zero outdegree.
The universal reference uses `m+2n` arcs.

The undirected prefix gives `(3,3)` at orders zero and one. At larger
orders the registered size is `(n+1,m+D)`, where `D=2` when exactly two
source vertices have degree one and `D=n` otherwise. The universal
reference always uses `m+n` edges at these orders.

| Registered source and destination | Exact target from the verified stages |
| --- | --- |
| Directed Hamiltonian cycle → longest path | `(3n+1, 2n+m, 3n+1)` as vertices, edges and threshold at `n≥2`. Otherwise `(2,0,2)` |
| Directed Hamiltonian path → undirected Hamiltonian path | `(3N+1,2N+M)` as vertices and edges |
| Directed Hamiltonian path → fixed-endpoint directed Hamiltonian path | `(N+1,M)` as vertices and arcs, with endpoints `0,N` |
| Directed Hamiltonian path → longest path | `(3N+1,2N+M,3N+1)` as vertices, edges and threshold |
| Undirected Hamiltonian path → TSP | `N` vertices, `P=N(N-1)/2` one-bit weights, zero budget of width one, `P+1` payload bits |
| Undirected Hamiltonian path → longest cycle | `(N,M,N)` as vertices, edges and threshold |

The fixed-endpoint path redirects arcs into root zero to the new last
vertex. Its labeled arc tape has the same cardinality on every loopless
input. [Piecewise sizes](NativePathRouteSizes.lean) · [Arc cardinality](SplitArcCardinality.lean)

The standalone undirected Hamiltonian path → longest path reduction
keeps a nonempty source graph and sets the threshold to its order. Its
empty path maps to the one-vertex graph with threshold one, because a
longest-path witness uses at least one vertex. Lean proves every positive
target needs at least one vertex. It also proves that an order-only
threshold on the unchanged graph must equal its order at every order of
at least two. This includes comparisons with threshold zero.
[Standalone reduction and bounds](RegisteredLongestPath.lean)

## Size comparisons

The endpoint-sensitive prefix never increases the order or the number of
edges or arcs. For directed inputs, the suffixes to undirected Hamiltonian
path and longest path preserve its edge savings, and the fixed-endpoint
split preserves its arc savings. The undirected longest-cycle suffix preserves the edge
savings, while the dense TSP payload depends on the retained order. For
TSP, the zero/one suffix simultaneously attains minimum order, number of
weight slots, field widths and payload among complete unsigned formats
with an injective interface retaining those cycle vertices. [Route size comparisons](NativePathRouteSizes.lean)

A root mask restricts the source witness set to paths with admitted
endpoints. Any exact suffix preserves that restricted count. On positive
inputs, Lean proves that a recoverable positive factor for this class must
be one. [Count factor proof](NativePathPrefix.lean)

For a fixed source graph and one fresh root, Lean also proves a per-instance
exact minimum. Equality of the raw counts forces every source path to retain
both attachments. For directed paths the minimum uses one outgoing root arc
for each possible start and one incoming root arc for each possible end. For
undirected paths it uses one root edge for each vertex appearing at either
endpoint. A supplied complete source witness enumeration constructs those
masks and gives both witness maps. [Exact mask frontier](NativePathEndpointFrontier.lean)

For eligible orders, computing the minimum edge or arc count in this class
would decide Hamiltonian Path. The minimum equals the old graph's edge or
arc count precisely when the source has no path. A path makes both endpoint
supports nonempty. The registered degree rules attain the minimum on positive
directed inputs with both endpoints detected and positive undirected inputs
with exactly two leaves.

These comparisons use the existing labels and specified suffixes. The route
proofs cover both attachment rules. Optimality across other decompositions
remains open.

## Replay

Run `python -B -m np.research.native_hamiltonian_paths.verify` from the
repository root. The audit recompiles the Lean dependencies, checks the
exported declarations and compares labeled Python and Lean outputs.
For small inputs it enumerates both source and target witnesses and
checks the Python inverses. It also checks the exact support mask against
each eligible registered graph. [Verification receipt](../../results/native-hamiltonian-paths-lean.json)
