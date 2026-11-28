# Directed-to-undirected cycle splitting and a scoped size optimum

Proof date: 2026-11-04. The Lean library closes H02's ordinary witness equivalence, exact counting and complete vertex/edge parameter vector. It proves the matching simultaneous minimum (3n,2n+m) for uniform simple port templates. Machine runtime, port-gate compilers and unrestricted reduction optimality remain open.

## Actual target witnesses, forced paths and reconstruction

[TraversalNeighbors](../formal/NPFormal/TraversalNeighbors.lean) proves wraparound predecessor/successor inverses. At order at least three the two neighboring positions are distinct. A symmetric degree-two vertex must use both of its incident edges in any Hamiltonian permutation. The generic incidence/forward lemmas transfer that fact to the neighboring vertex; no intended gadget traversal is assumed. A one-neighbor vertex cannot occur in such a cycle.

[SplitPathGraph](../formal/NPFormal/SplitPathGraph.lean) defines the actual three-port graph. The existing mixed-radix equivalence labels `(u,r)` by `3u+r`. Internal edges join slots 0--1 and 1--2; each nonloop source arc u->v adds the undirected edge out(u)--in(v). The table is symmetric. Expansion maps every source permutation to its sequence of triples; traversal, root and canonical target orientation are proved.

[SplitPathContraction](../formal/NPFormal/SplitPathContraction.lean) covers every ordinary target witness. The middle vertex at root has label one. The target's first-neighbor < last-neighbor convention selects its forward orientation. Degree-two forcing then gives the root triple. After any forward triple, the next step follows an external source arc; the next in-port's forced middle edge and injectivity force the following triple. Induction covers all blocks and the final wraparound.

The decoder reads the source coordinate of each block's first port. Target injectivity proves source injectivity; target surjectivity onto each in-port proves source surjectivity. Root and all source arcs are preserved. `reconstructed` and `contracted_expansion` prove both inverse laws. This supplies an actual permutation decoder, not a search over all source solutions.

[DirectedSplit](../formal/NPFormal/DirectedSplit.lean) connects those maps to the ordinary Hamiltonian witness relations. `reduction` is parsimonious, `count_eq` proves equality of complete finite solution counts, and `vertices` proves N=3n for n>=2. At n=0 or n=1 both solution sets are empty and the target is the empty undirected graph. Canonical reversal accounts for the two traversal directions, so this construction has factor one.

Python's full size vector is N=3n, M=2n+m at n>=2 and (0,0) below that threshold. `TemplateCostBounds.split_parameters` and `small_parameters` prove both coordinates, using the reusable unordered-edge bijection below. Exact edge lists and both parameters are also independently compared on every fixture.

## Precisely quantified simultaneous minimum

[UniformCycleTemplate](../formal/NPFormal/UniformCycleTemplate.lean) defines the allowed class rather than leaving it implicit:

* Copy one fixed simple undirected k-vertex table identically for every source vertex, with k>=2.
* The designated in/out ports are 0 and k-1. Each source arc adds exactly out(u)--in(v).
* No global vertices, extra cross-copy wiring, shared copies or instance-dependent tables are permitted.
* Decision equivalence must hold for every source digraph with n>=2.

`size_lower_bound` proves k>=3. `TemplateCostBounds.internal_edge_minimum` applies correctness to a positive directed two-cycle. A nonport vertex in one copy has no external neighbors; a Hamiltonian traversal forces two distinct internal neighbors, hence at least two internal template edges. The generic count formula then gives N=n*k>=3n and M=n*e_template+m>=2n+m. `simultaneous_optimum` compares both actual destination coordinates with H02. The exact three-vertex path attains both bounds at once.

The lower bounds require only decision correctness, so they apply to pure parsimony and every positive uniform count factor. Factor one is allowed in that uniform class, and the exact construction attains its minimum. A requirement of strict multiplicity greater than one is a separate attainment problem; no strict-factor minimum is claimed here. The proved bounds rule out a smaller division alternative within this class, so the exact path already meets the project's size-retention policy. Mixed templates, sharing, anchors, different external wiring and unrestricted reductions remain outside the theorem. For example, an order-two directed graph can be decided by checking its two possible arcs: a positive instance has one cycle and can map to an undirected triangle, using three vertices rather than the raw splitter's six. Such a size-specific branch is outside the uniform-copy model. Its frontier/runtime admission is a separate implementation task; the scoped theorem is not a global optimum claim.

[TwoPortObstruction](../formal/NPFormal/TwoPortObstruction.lean) provides the complete two-vertex exclusion. Every symmetric loop-free table on two labelled ports is determined by whether its one possible edge is present; `two_vertex_signature` proves this classification.

* Edge absent: a directed two-cycle has a source witness but its target is two disjoint external edges, with no Hamiltonian cycle.
* Edge present: arcs `(0,1),(0,2),(1,0),(2,0)` form a bidirected star without a directed Hamiltonian cycle. Its two-port target has the canonical cycle `(0,3,2,1,4,5)`, omitting the root's internal edge.

The source/target positives are concrete checked witnesses. The negative statements follow from the reusable one-neighbor obstruction. `no_decision`, `no_exact` and `no_uniform` rule out any decoder or reconstruction machinery for these maps; an integer multiplier cannot repair a satisfiability mismatch. These are elementary obstructions, with no mathematical novelty claimed.

## Reusable unordered-edge accounting

[FiniteEdgeCodes](../formal/NPFormal/FiniteEdgeCodes.lean) supplies canonical endpoint sorting, uniqueness under reversal, recovery of the other endpoint and a two-distinct-edges cardinality bound. [TemplateEdgeCounts](../formal/NPFormal/TemplateEdgeCounts.lean) constructs a bijection

```text
source vertices x internal unordered template edges
    + directed nonloop source arcs
  <-> target unordered edges.
```

Both edge-code inverses are proved. Equal copy indices select an internal edge; distinct copy indices select a source arc, whose direction is recovered from its in/out port types. Opposite source arcs stay distinct after endpoint sorting because the two ports are distinct. `edge_count` gives M=n*e_template+m for every template of order at least two and every source universe, including zero and one. Symmetry and absence of loops are proved. No Hamiltonian reduction-correctness premise is needed for this accounting theorem, so it also covers templates that fail decision correctness.

## Python refinement and bounded validation

[SplitFixtures](../formal/SplitFixtures.lean) and [check_split.py](../formal/check_split.py) cover all directed graphs through source order three and three order-four profiles (empty, cycle and complete): 73 graphs, 18 positive and 55 negative. All 2,514 source functions are checked. The 211,005 target function comparisons are exhaustive through source order two; the remaining 67 profiles use a complete, independently reproduced structured inventory of expansions, swaps, rotations and individually reversed triples. Every source and target witness inverse is compared with the actual Python H02 encoder/decoder.

Independent native target enumeration matches the independent source permutation oracle on every profile: 24 source models and 24 target models, with all images/reconstructions checked. Targets of order at most six are also checked against complete target permutation enumeration. No enumeration of all 9^9 or 12^12 target functions is claimed. All 636 emitted unordered edges match Python exactly. The two excluded templates have separate complete counted-function inventories, totalling 46,943 functions, with independent counts (1,0) and (0,1). Those count-only profiles are kept separate from pointwise valuation totals.

Seven corruption checks reject an altered target order, a missing forced edge, wrong expansion/contraction maps, incomplete source/target inventories and an erased two-port false positive. The fixture imports only its dependencies and JSON support; its standalone run/checks peaked at 961,536,000 committed bytes under the 2 GB job limit.

The new `TemplateEdgeFixtures` exhaust all 74 simple template tables on two, three and four vertices against every source digraph through order three: 5,180 profiles. They compare all 298,794 unordered candidate pairs, 57,084 diagonal values, all 55,709 internal/external edge-code products and all 55,709 target reconstructions. There are 83 empty-edge profiles. Seven additional corruptions reject a wrong edge count, role tag or source-arc direction, missing code/pair, self-loop and omitted empty profile. This checks the general accounting separately from the H02 witness proof. Its standalone run/checks peaked at 930,222,080 committed bytes.

The global audit now includes these declarations and fixtures. Formal witnesses/counts and the scoped simultaneous size optimum are unrestricted in source order within their stated hypotheses; finite comparisons support the Python refinement. They do not prove the Python interpreter or Turing-machine runtime. RR006 records the formal library contribution; full k=50 closure remains open.
