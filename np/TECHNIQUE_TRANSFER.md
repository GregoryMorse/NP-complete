# Tracing solver techniques through gadgets

This is a research obligation at **every proposed square expansion**, not a one-time analogy exercise. Under the revised sparse-basis policy, proofs/traces can compose through primitive gadget interfaces rather than requiring handwritten files for every ordered pair. The aim is native operations with the same semantic effect and measured usefulness. Equal sets of efficient techniques across all domains are a hypothesis, not a consequence of NP-completeness or witness bijections. [The full directional ledger](TRANSFER_LEDGER.md) tracks all 91 named SAT techniques without declaring them already transferred.

## The invariant to preserve

For a bijective reduction f with witness map phi, represent a source search state p by its set of compatible source witnesses W_p. A target state q must satisfy:

```
compatible_target_witnesses(q) = {phi(w) : w in W_p}.
```

A sound target deduction C' pulls back to the source constraint `C(w) = C'(phi(w))`. Conversely, a source operation must be pushed through the encoder and reconstructed in the target's native constraint language. A full-witness bijection does **not** guarantee that partial assignments, graph-edge states, or compact learned clauses correspond one to one.

The translated state can require a disjunction, a global constraint, or an interface relation rather than another partial assignment. A technique that is cheap in one representation can cause a large expansion in another. Keep shared expression DAGs/constraint objects when justified, and report time/space/propagation costs separately. Never infer solver competitiveness from a reduction's polynomial construction time.

## First worked trace: the SAT → 3-SAT prefix gadget

R02P replaces a long clause by prefixes with full definitions. In the four-literal case, let `z iff (a or b)` and retain `(z or c or d)`. The source clause is `(a or b or c or d)`.

| Target-side constraint/operation | Exact source-domain pullback | Consequence |
|---|---|---|
| `z = true` | `(a or b)` | A disjunctive constraint; do not arbitrarily choose a or b. |
| `z = false` | `a = false` and `b = false` | Two forced source literals. |
| Learned binary clause `(not z or c)` | `(not a or c)` and `(not b or c)` | One target binary becomes two source binaries. |
| Branch on z | Branch on `(a or b)` versus `(not a and not b)` | Disjoint source witness partition of sizes 12 and 3 for this example. |

No conjunction of source unit literals represents the first branch. This illustrates why tracing just literal assignments would miss a real operation. [test_transfer.py](tests/test_transfer.py) checks these truth tables, the witness partition, and all 243 partial-assignment contexts of the five-variable target against the bijection.

Longer prefixes require a compositional shared relation, not repeated unbounded formula expansion. The reverse trace must also handle a target technique assigning or eliminating an auxiliary that was not an explicit source variable. Reduction-private metadata should identify each auxiliary's defining expression and each gadget's boundary ports.

## Gadget interface record

For each gadget record input/output ports and types, internal variables/vertices/edges, boundary relation, allowed connectivity states, unique-extension law or counterexample, and the exact local size vector. For Hamiltonian gadgets the interface includes traversal order/connectivity: degree constraints alone do not rule out an unintended path exit or an internal subtour.

Attach each solver mechanism to this record:

```text
technique_id, source_domain, target_domain, reduction_variant
source_state_predicate, translated_state_relation
trigger, translated_operation, reason/certificate
soundness_argument, full-witness and partial-state tests
exact local operation/space accounting and global composition bound
deterministic scheduling/tie rules
microbenchmarks, ablation results, held-out whole-instance results
status: native / derived-tested / benchmarked / blocked-by-representation / open
```

“Blocked by representation” and “open” remain visible research gaps, not claims that the domains already have equivalent operational power or performance.

## Required transfer work at each expansion

1. Freeze the new relation and chosen primitive or reviewed composed constructions. Identify and test every new gadget interface.
2. For every adopted technique, trace it over new primitive edges and derive composed traces where the state language supports them. Reuse proofs only when assumptions match; retain disjunctions/shared relations instead of silently expanding them into exponentially many cases.
3. Derive the native operation and its reason. Unit/degree forcing, failed assumptions, autarkies, cuts, structural equivalences, and variable elimination have different semantic obligations.
4. Check the commuting-state relation on all tiny boundary assignments/connectivity states, including no-solutions and unique/multiple-completion states.
5. Check that branching is exhaustive/disjoint for counting, and that pruning has a sound witness argument. Autarky/symmetry decision pruning does not pass by default.
6. Measure operation count, workspace, propagation strength, learned-constraint size, and the whole solve/count pipeline. Reject certified dominated implementations under the same scenario; retain measured tradeoffs.
7. Implement a deterministic schedule and benchmark an ablation. A derived operation with no demonstrated benefit is still useful research data but is not advertised as a performance breakthrough.

The covered implementation/counting frontier is now K=5. The [91-technique SAT index](SAT_TECHNIQUES.md) is a review/implementation backlog; it does not claim 91 optimizations have been implemented or transferred. Transfer completion and literature optimality remain distinct from passing the parsimony gate.

## K=3: native degree propagation and traced row states

The H03 metadata exposes row ports, separators, relation vertices and functional OR gates. The native graph solver reads adjacency alone. It implements singleton successor/predecessor propagation, minimum-domain successor branching, and rejection of proper subtours. It does not consult source assignments or use SAT to solve target graphs.

| Mechanism | Gadget trace / native operation | Evidence and limits |
|---|---|---|
| Branch or force a source bit | Require the arc from the preceding separator into the corresponding row's first endpoint (true) or last endpoint (false). Guards then propagate row orientation. | All partial source cubes on seven boundary formulas compare native constrained target enumeration with encoded compatible source witnesses. |
| Exactly-one unit propagation | A vertex with one remaining successor/predecessor forces that arc; remove its row/column competitors. A relation vertex with only one possible true occurrence forces that detour. | In/out degree constraints are valid in every cycle. All 729 arc partial states on a complete directed triangle agree with permutation enumeration; gadget exact-one tests cover all 64 signed/repeated triples over two variables. |
| Failed edge assumption | An arc assumption whose native completion set is empty may be forbidden; this is a deduction, not just a branching score. | Required/forbidden-arc solver interface is implemented and tested. Proactive failed-assumption scheduling/learning is still pending. |
| Subtour exclusion | For a chosen proper cycle C, learn the valid nogood OR(not edge) over C. The native solver prevents tail-to-head closure until its component spans every vertex. | Every proper 2-/3-cycle constraint on the complete four-vertex digraph has no full HC extension; all full spanning cycles remain permitted. No persistent learned-clause database or backjumping is implemented. |

[test_graph_transfer.py](tests/test_graph_transfer.py) checks commuting witness **sets**, not just equal totals. Native branching partitions by distinct successors, preserving exact enumeration. SAT prefix branching may still pull back to a disjunction (above), and functional OR/slack rows need their defining expressions for a compact source trace. Graph-side minimum-domain branching resembles SAT's most-constrained branching, but equivalent heuristic ordering or performance is not claimed.

The shared technique program is incomplete: DPLL caching/decomposition, graph domain-size heuristics, SAT preprocessing, learning, and restarts still require more general traces and ablations. The source index is not promoted to an operational cross-domain equivalence claim.

## What a gadget guarantees, and what it does not

For a full-witness bijection phi, any target witness predicate Q pulls back exactly to Q(phi(w)); source predicates push forward through the decoder. That establishes semantic transport. It does not give a compact representation of all compatible partial witnesses, an equally strong propagator, short explanations or comparable runtime. A unary target assignment may become a source disjunction; a graph cut may become a global Boolean relation; boundary elimination can create many connectivity states.

The promising common mechanisms are degree/cardinality propagation, failed assumptions, explained conflicts/nogoods, reversible trails, watched support, structured branching, and boundary-dependent caching. Each still needs a native formulation, count-safety argument, implementation and performance experiment. Decision-safe autarky elimination or symmetry pruning is not automatically count-safe. Solver transport via constructing another instance is a valid reference solver but is not itself a native transferred technique.

[Rubin's local source is now audited](RUBIN_AUDIT.md). Its §7 component replacement/composition connects directly to SAT elimination and caching, provided the interface carries connectivity and completion counts. The implemented two-terminal example has two original cycles versus one unweighted skeleton cycle. The message restores the multiplicity; arbitrary multi-path separator states remain pending. F7/F8 reachability and F9 articulation pruning are now implemented in reference DFS and independently count-tested.

## K=4: forced undirected paths and selector disjunctions

The new UHC solver maintains unoriented selected edges, residual degree requirements and path components. A vertex needing both remaining edges forces them; selected-degree two deletes competitors. Closing a proper path into a cycle is forbidden. Edge include/exclude branching is disjoint and avoids speculative orientations of every forced path. Only the final cycle chooses its canonical orientation. This directly exploits H06's forced middle vertices without source metadata.

H06 maps a source bit assignment to a physical undirected entry edge `{3*entry+2,3*row_endpoint}`. The forced in-middle-out paths make its logical direction unambiguous up to the globally quotiented reversal. Required/forbidden edge states are implemented natively.

H07 maps a source non-anchor edge to the disjunction of its two external arc orientations. Anchor-edge constraints restrict the selected incident pair. The native implementation of this trace branches over compatible pairs and the required edges' possible directions; branches are disjoint because exactly one pair is selected and a proper 2-cycle cannot use both orientations of a source edge. An excluded source edge forbids both target arcs. Replacing this disjunction with one arbitrary arc would lose witnesses.

[test_k4_transfer.py](tests/test_k4_transfer.py) verifies native UHC propagation on all 729 K4 edge contexts against permutations, all corresponding selector target-state unions against encoded source witness sets, and SAT partial cubes through H06. [K4.md](K4.md) gives the gadget proofs, exact counts and limits. These are implemented local state transfers; broad preprocessing/learning/restart/caching equivalence and competitive performance remain open research work.

## K=5: functional arithmetic and periodic structural reasoning inside SAT

[T01](TSP_SAT.md) represents a tour by its edge set and uses fully defined degree, reachability and binary arithmetic gates. This gives ordinary parsimony with no division parameter. The edge variables expose a native graph interface even after signed variable renaming and clause reordering.

[structural.py](structural.py) now binds that complete verified interface in a host CNF and periodically derives proper-subtour clauses during DPLL. Each reason carries a checked cycle certificate. A host containing only degree constraints is rejected, since two disconnected triangles can satisfy those constraints. Pattern discovery can be heuristic; pruning requires the certified semantics or another sound entailment proof.

The [toy ablation](results/structural_benchmark.json) preserves all 60 models and reduces nodes from 159 to 145 with every-node checks, while some less frequent schedules are slower. [STRUCTURAL_SAT.md](STRUCTURAL_SAT.md) records exact scope, 1,200 reason validations, polarity/renaming tests, and the remaining discovery/benchmark work. This is an implemented native deduction inside SAT, not merely solving a transformed graph instance. It supports the user's proposed experiment without claiming that all uncommon patterns are cheap or broadly beneficial.

## Determinism and a future C implementation

Use explicit stable literal/vertex IDs, fixed tie-breaking, reproducible restart schedules, integer arithmetic, deterministic traversal orders, and logged configuration. Randomized search/approximation remains a separately labeled optional track. Python sets/dictionaries must not make branching depend on accidental iteration order.

Keep pure verifiers/reference solvers, the mathematical reduction, gadget metadata, native solver state, and reason/certificate checking separate. Prefer contiguous IDs, bitsets, reversible trails, and explicit watch/support structures where measurements justify them. A future C port should run the same fixture corpus, exhaustive count tests, trace tests, and certificates; shared tests do not by themselves prove equivalence of the Python and C implementations.


## K=10 extension

Complete-witness and partial-state interfaces now include [binary ILP, vertex subsets and indexed exact cover](CLASSIC.md). A concrete [ILP row module](linear_transfer.py) has crossed into SAT, with exhaustive small signed-row reason checks and host count preservation. Coloring bounds, Algorithm X support choices and residual caches are implemented native donors, not already transferred to arbitrary CNF. See [research priorities](TRANSFER_PRIORITIES.md) and [Lean boundaries](LEAN_PLAN.md).
