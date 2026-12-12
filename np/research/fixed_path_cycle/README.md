# Fixed-endpoint Hamiltonian path to directed cycle

The construction keeps the old labels and adds a fresh vertex labeled
`n`. Its two incident arcs are `t→n` and `n→s`. A path from `s` to
`t` is encoded by appending `n` and rotating the resulting directed tour
to start at zero. The decoder cuts at `n` and starts immediately after
it. This preserves the ordinary witness count. If `s=t` and `n>1`,
the source has no witness and the construction emits an empty digraph.
The singleton source instead produces a directed two-cycle.
[Witness proof](FixedPathCycle.lean) · [Rotation proof](RootedLastCycle.lean)

## Arc frontier

Every old arc leaving `t` or entering `s` is unusable. When `n>2`,
the direct arc `s→t` is also unusable, since a spanning path must visit
another vertex between its endpoints. Both masks share the same witness
proof. The registered reduction uses the tighter mask. On the nonconstant branch it has `n+1` vertices
and `2 + |{(u,v) ∈ A : u ≠ t, v ≠ s, (n ≤ 2 or (u,v) ≠ (s,t))}|` arcs.
In terms of source arc statistics, the old-arc count is
`m - (outdegree(t) + indegree(s) - [t→s]) - [n>2 and s→t]`.
[Mask semantics](FixedPathArcMask.lean) · [Exact arc counts](FixedPathArcFrontier.lean)

Fix the old labels, the fresh vertex, and its two attachment arcs. Use
one old-arc mask for every simple directed input with the same distinct
endpoints. Every surviving nonloop arc can occur consecutively in a
vertex order with those endpoints. Make that order the only directed
chain in the source. Removing the selected arc leaves its tail without
an outgoing arc in the target, so even decision completeness forces the
mask to keep it. The tighter mask attains the arc minimum in this class.
The same lower bound applies to positive count recovery, since it
requires decision completeness. Other layouts and input-dependent
masks are outside this comparison.
[Permutation probes](FixedPathArcProbes.lean) · [Forced arcs](FixedPathArcMinimum.lean)

## Composition and replay

The same bijection feeds the six registered routes to undirected cycle,
TSP, directed path, undirected path, longest path and longest cycle.
The typed compositions reuse the existing suffix proofs.
[Composition proofs](FixedPathRoutes.lean)

Write `(N,M)` for the intermediate directed cycle size on the nonempty
branch. The following sizes also account for the equal-endpoint false branch.

| Route destination | From nonempty directed cycle | From empty directed cycle |
| --- | --- | --- |
| Undirected Hamiltonian cycle | `3N` vertices, `2N+M` edges | Empty graph |
| TSP | `3N` vertices, `P=(3N)(3N−1)/2` one-bit weights, zero budget of width one | Empty weighted graph, zero budget of width one |
| Directed Hamiltonian path | `N+1` vertices, `M` arcs | Two vertices, no arcs |
| Undirected Hamiltonian path | `3N+1` vertices, `2N+M` edges | Two vertices, no edges |
| Longest path | `3N+1` vertices, `2N+M` edges, threshold `3N+1` | Two vertices, no edges, threshold two |
| Longest cycle | `3N` vertices, `2N+M` edges, threshold `3N` | Empty graph, threshold zero |

Run `python -B -m np.research.fixed_path_cycle.verify` from the repository
root. The replay compares both primitive masks with Lean, identifies the
registered mask using a three-vertex probe, and checks both witness maps
against complete source and target inventories on the small fixtures.
It also rejects every tested single deletion from a spanning chain.
[Verification receipt](../../results/fixed-hamiltonian-path-cycle-lean.json)
