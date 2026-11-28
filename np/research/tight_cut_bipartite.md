# Tight cuts and bipartite edge subsets: candidate exact bridge

Research date: 2026-10-28. **Not admitted to the reduction registry or selected square.** This is a locally derived conditional construction, with a general argument and finite prototype checks. Prior-art and size-frontier review remain pending; no novelty or optimality claim is made.

The target source definition is Liverpool's [Bipartite Subgraph, number 5, GT25](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html): witnesses select at least k edges whose spanning subgraph is bipartite. Witnesses are edge subsets, not their possible vertex two-colorings. The source's positive threshold restriction needs the constant-case adapters below. Balanced complete bipartite subgraph is a separate problem.

## A free-port connector

Take two existing ports u and x. Add private vertices v,a,b,c,d and edges

```
u--x--v
u--a--b--v
u--c--d--v
```

There are five added vertices and eight added edges. For every fixed coloring of u and x, the maximum cut contribution is seven, with exactly one private completion:

```
v = a = c = not u; b = d = u.
```

When u and v differ, both length-three paths can contribute three, uniquely. The length-two path then contributes one for either choice of x. When u and v agree, the length-three paths contribute at most four together and the short path at most two, giving at most six. Thus the connector imposes no constraint or multiplicity on x at its maximum score.

## Conditional construction and exact sizes

Let G be a nonempty simple undirected graph with n vertices, m edges and c connected components, counting isolated vertices. A cut is a full Boolean vertex vector with vertex 0 fixed false. Require a **proved global upper bound U on every cut**, and count cuts meeting threshold U. U may be unattainable. Computing the optimum is not an operation in the construction.

Set h=c-1. For each component not containing vertex 0, choose its smallest vertex x and insert the connector with u=0. Its ports were in different components, so u--x was not an existing edge. Call the resulting connected graph H. Define

```
N = n + 5h
M = m + 8h
T = U + 7h
D = M - T = m - U + h
```

The target asks for bipartite edge subsets F of H of size at least T; equivalently delete at most D edges to make H bipartite. The witness has M edge-selection bits. With vertex IDs of width b_v=max(1,bit_length(N-1)) and the repository's signed threshold width b_T, the graph endpoint payload is 2M*b_v and integer payload b_T. Component computation and gadget emission are linear in n+m before canonical edge sorting. No input coefficient is expanded in unary.

Every cut of H has size at most T: old edges contribute at most U, each connector at most seven. Equality requires an old cut of size U and the unique completion of every connector. This gives a bijection from the source cuts to the maximum cuts of H, retaining vertex 0 as the anchor.

For a connected graph H, a maximum-cardinality bipartite spanning edge subgraph F is connected. Otherwise an H-edge between two components of F can be added after independently flipping a component's two-coloring, increasing its cardinality. Also, the maximum number of edges in a bipartite subgraph equals the maximum cut size: a bipartite subgraph's two-coloring extends to a cut containing all its edges, while every cut edge set is bipartite.

Consequently any target witness with at least T edges has exactly T, is connected, and is the entire crossing edge set of its unique two-coloring with vertex 0 false. Decode by BFS and restrict to the original n vertices. Encode by extending the source coloring through the connectors and taking all crossing edges. Both inverse laws follow, and **no division factor is needed**. If U exceeds the true maximum, both witness sets are empty.

The global-bound premise is essential. A triangle at ordinary threshold 1 has three anchored cuts meeting the bound but six nonempty bipartite edge subsets. Connectivity alone does not repair loose thresholds.

For Liverpool's positive threshold convention, the n=1, m=0, U=0 case maps to a single edge with threshold 1. An empty-graph source relation requires an explicit true/false adapter. A fixed false target is a triangle at threshold 3. These adapters have not yet been integrated into a public constructor.

## Applicability to the existing SAT cut recipe

The current SAT-to-cut construction in [cuts.py](../transforms/cuts.py) has the required upper-bound property, by its nonnegative penalty argument in [K25.md](../K25.md). In its general case E is the sum of nonnegative functional-gate and clause penalties. With false anchor, signed cut score is C-2E/g and C=2E(0)/g is nonnegative. Let H_hard be the hard-path maximum, L the total soft-edge mass, L_minus its negative mass, and priority=L+1. The emitted threshold is H_hard+C+L_minus.

If any clone has the wrong relation to its port, its hard paths lose at least priority; the entire score is at most H_hard-priority+L=H_hard-1, below threshold. If all clones have the correct relation, the signed score is at most C, and hard paths contribute at most H_hard. Equality forces E=0 and the unique alternating hard-path completions. Unit-only recipes have threshold equal to their total edge count. The fixed false recipe has no cut meeting its upper bound.

This is a candidate route from SAT, not a public direct constructor yet. The cut emission can be shared as a pure recipe when implemented; an optimizer or instance-specific solution count must never be used to discover U inside a reduction.

## Independent finite evidence

[Prototype evidence](connected_cut_prototype.json) is generated by

```
python np/tmp/tight_cut_bipartite.py
```

It checks all 128 private assignments across the four port settings. It also covers all 75 simple graphs of orders 1 through 4 at both U=optimum and U=optimum+1: 150 cases, 75 positive and 75 zero-count. The optimum oracle selects these tiny test fixtures only; the constructor receives U and never calls it. Target witnesses are independently enumerated as deleted edge subsets and checked by BFS. All 170 accepted target witnesses are connected, decode correctly, and satisfy both inverse laws. Maximum tested target order is 19, with 24 edges and deletion budget 3. The loose-threshold triangle counterexample is tested too.

Remaining admission work: freeze the native edge-subset relation and full BVA fixture library; implement an independent native solver and count oracle; build a functional outgoing SAT verifier with unique color choices per component; integrate constant adapters, full size programs and positive/strict fixture policy; investigate best-known alternatives and benchmark the native methods. The selected square remains at 50 until those gates pass.
