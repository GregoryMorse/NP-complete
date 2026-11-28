# Family hubs and spokes: the strategy after K=50

Decision recorded 2026-10-29. Finish the current K=50 proof program first. Then organize the larger inventory into mathematical families and, where useful, subfamilies of roughly 30 canonical problems. This is a plan for the next stage; the current routes and problem definitions are not reassigned here.

## Maintained constructions versus logical pairs

Use a dense direct-reduction square within each small family, choose an explicit hub for each family, and connect the hubs with reviewed directed bridges. A cross-family route is source -> source-family hub -> destination-family hub -> destination. Keep useful direct shortcuts beside these routes, with the same scenario and count contracts.

For family sizes s_i and F hubs, maintaining the local squares and all nonidentity directed hub bridges requires

```
sum(s_i^2) + F(F-1)
```

cells including identities. Each cell may still need multiple contract/scenario variants; these counts do not count all such variants. An illustrative balanced partition of 899 nodes into 30 groups has 29 groups of 30 and one of 29: 26,941 local cells plus 870 directed hub bridges = **27,811 maintained cells**, compared with 808,201 logical ordered pairs. This counts constructions to maintain, not a reduction in the number of possible queries or a bound on instance size/runtime. The current 899 entries are source records, not 899 already-audited distinct canonical nodes, so this is a planning estimate.

A sparser option keeps only bidirectional member/hub spokes: 2(899-30) + 870 + 899 identities = 3,507 maps. It sacrifices some direct intra-family routes. Prefer dense local squares where they preserve smaller constructions and native solver structure. A single universal hub is another baseline, but should not silently replace better family bridges.

## Admission of a family and its hubs

- Review canonical problem meanings, aliases, restrictions, decision/optimization/counting status and witness conventions before grouping. The existing broad buckets are an index, not a final 30-family partition.
- Keep approximately 30 as an organizational target; split a large family by genuine mathematical interfaces, not arbitrary record ranges.
- Choose hubs by representation size, bit widths, sparse/dense regimes, count spectra, boundary signatures and useful native reasoning interfaces. Several hubs or explicit normalized variants may be needed.
- Admit each directed bridge only with its actual contract. Pure parsimony, positive uniform factors and decision-only maps have different uses. A reverse bridge or a raw/normalized count conversion must not be assumed from the forward bridge.
- The broad census contains adjacent and unresolved classifications. Not every record is eligible for every hub bridge. Missing or impossible bridges remain explicit.

## Reusable proof and execution interfaces

Each edge needs a typed witness relation, instance map, encoder/decoder, source-computable count factor where applicable, complete parameter program and evidence scope. Compose factors at the actual intermediate instances. The new Lean `UniformReduction.trans` proves this witness algebra. `PrivateBlocks` proves decision, exact and uniform gluing under explicit retained-boundary, private-disjointness and projection-soundness hypotheses.

Evaluate exact source-to-final parameter programs along a route, including clause histograms, dimensions, weight/threshold bit widths and shared structures. A route with fewer hops need not have smaller instances. Retain compatible Pareto alternatives, and add a direct shortcut when it improves a relevant parameter region. Local gadget minima do not imply global route optimality.

Generate logical routes lazily from these reviewed edges. Store reusable stage programs and proof dependencies rather than writing a new implementation for every endpoint pair. Cache only under complete instance/representation/contract keys. The existing route executor already checks actual intermediate instances, witnesses, factors and parameter snapshots; its Python implementation remains a separate formal refinement obligation.

## Technique transfer

Within a family, share state models, propagation/reason certificates, branching interfaces, count reconstruction and fixtures. Transfer between hubs through those interfaces, then specialize to native endpoints where useful. A semantic witness equivalence supports correctness transport; operational transfers additionally need mapped partial states and compact explanations.

Benchmark recognition, checking, explanation size and solver time on held-out families. Periodic checking and shared expression DAGs can control overhead. The topology reduces duplicated engineering; it does not establish equal solver performance in every domain or certify every proposed transfer as a new result.

## Current boundary

The active milestone remains [K=50](K50_CLOSURE.md). Generic composition, private-block gluing, shared-phase counting and additive-layout lower bounds are now Lean-proved. Concrete graph/arithmetic adapters, remaining OR4 clause/occurrence bounds, route frontiers and unrestricted global optimality remain separate work. No family expansion or hub-routing reassignment is claimed complete by this document.
