# Sparse reduction basis and reviewed composed fallbacks

Policy updated 2026-10-28: retain ordinary witness bijections and useful smaller reductions with proved uniform multiplicity and exact division. K=25 has separate complete raw-recovery and explicit normalized-exact views. Every composition exposes its stages, parameter program and factor. [Current contracts and proofs](K25.md). The ordinary gate fields below retain their narrower meaning.

## Store a graph, not a handwritten complete matrix

With r distinct eligible problem relations there are r(r-1) ordered off-diagonal pairs and r^2 cells with identities. For 899 hypothetical distinct eligible relations this is 807,302 off-diagonal pairs. The 899-record census actually includes aliases and classification gaps, so it must not be turned blindly into 899 mutually parsimonious nodes.

Maintain a small backbone of well-tested primitive reductions. Two maps connecting each new relation to and from a backbone node can supply logical all-pairs reachability using only 2(r-1) primitive edges. A directed cycle is an even sparser connectivity witness but can impose long, expensive routes. Neither construction count nor hop count is an efficiency objective. Keep exceptional direct shortcuts where they improve size, bits, workspace, propagation or useful structure.

```mermaid
flowchart LR
    A[New relation A] <-->|two verified primitive maps| H[Backbone relation]
    B[New relation B] <-->|two verified primitive maps| H
    H <-->|two verified primitive maps| C[New relation C]
```

A-to-B, B-to-C and the other ordered routes can reuse those edges. The drawn hub is a design pattern, not a requirement to force every instance through SAT.

Each primitive needs its exact relation, witness maps, parameters, paper/proof locator, and count tests. Routes are composed on demand; do not construct hundreds of thousands of intermediate instances just to fill a report. Exact aliases can share a node only after checking parser/witness/parameter adapters. A source restriction inherits one-way inclusion; the reverse direction does not follow automatically.

## What is implemented

- [routing.py](routing.py): `build_path`, `compose_reductions`, `build_route`, bounded `candidate_paths`, and `route_coverage`.
- [routes.json](routes.json): 605 route records across the raw and explicit variant nodes; every admitted composition has an exact parameter program. Two historical routes remain reference-only. Five older fallbacks also have flattened piecewise maps.
- `python -m np --routes 12`: reports **144/144** cells covered by 49 direct cells, 87 reviewed compositions and eight generic identities. Active K is now 12. [The first-25 audit](PARSIMONY.md) keeps missing and impossible cells explicit.
- `python -m np --matrix K` retains its direct-only meaning. `--gate K` now accepts certified direct maps, checked identities on implemented relations, and reviewed parsimonious fallbacks.

The current automatic fallback review scope is the **registered implementation set**: no direct bijection for that ordered pair is registered. This is not a claim that no better construction exists anywhere in the literature. Where direct competitors exist, explicit compositions still execute and can be compared, but bounded path discovery alone does not certify a scenario frontier or select a cheapest route. Future audited cost-region certificates can refine selection without changing the witness interfaces.

`candidate_paths` enumerates simple paths with explicit hop/result caps. It is discovery, not exhaustive global optimal routing. Bounds, truncation and review status are returned. Source promises, counting contracts and applicability travel with the edges; unknown/factor/projected results are not silently promoted to a parsimonious route.

## Composition theorem and implementation checks

For reductions A->B and B->C with witness bijections phi and psi, the map psi(phi(w)) is a bijection; its inverse applies decoders in reverse order. This proof composes no matter how large the witness sets are. It is why independently validating every endpoint pair forever is unnecessary once the primitive constructors and generic composition mechanism are trusted.

The code still checks:

1. Both relation IDs **and actual intermediate instances** match.
2. Each stage's emitted size and full parameter vector agree with its independent formula.
3. Encoding proceeds forward and decoding backward, validating every intermediate witness.
4. An all-bijective chain remains bijective. A chain containing a decision-only edge is conservatively decision-only; counts do not become safe merely by chaining.

The composed record includes primitive IDs, formula program, source shape statistics and every intermediate parameter vector. Histograms, minimum degree and bit widths must not be dropped. General exact maps are retained as a typed composition program; five earlier reviewed routes additionally have flattened source-to-final closed forms, including constant cases. New K=10 routes use exact functional substitution of their recorded stage formulas and source-dependent structural statistics; these are not falsely presented as polynomials in n,m,k alone. Numeric output counts are not construction runtime, Python memory or a solver-performance theorem.

For decision-only chains, final fibers sum downstream multiplicities over compatible intermediate witnesses. Products of global factors are valid only when the needed factor is constant over those witnesses. The test chain R02D->H03 still has 15 source models and 24 final cycles and remains labeled decision-only.

Primitive bijection arguments and exhaustive tests are inherited. End-to-end tests validate the generic composition code and representative routes. TSP route endpoint enumeration is deliberately bounded to tiny cases; larger SAT->TSP routes use inherited H06/H05 correctness, exact parameter checks and individual witness inverses. Generating only encoded targets is **not** presented as exhaustive target counting.

## Exact cost example: avoid an unnecessary 3-SAT detour

For m>0 with no empty clauses, direct H06 from SAT to UHC emits

```
V = 9n + 126L - 96m + 51
E = 12n + 171L - 130m + 68.
```

Let S=sum max(width-3,0). The route R02P -> H03-3sat -> H02 emits

```
V_route = V + 477S
E_route = E + 648S.
```

The differences are nonnegative and strictly positive when S>0. This route is retained as a reference, not selected as a fallback over H06. The shorter H03->H02 has the same ordinary-case vector as H06, but materializes an intermediate graph; on the empty true formula it uses 6 vertices/edges versus H06's 3/3. Shared gadget proofs do not justify calling extra transformations free.

Lean proves the two size differences for every nonempty formula without an empty clause. It also proves that the width compiler preserves the empty-clause test and leaves formulas with no clauses intact. Together with the tiny graph cases, this gives direct H06 a simultaneous vertex and edge minimum among the three named layouts for every CNF input. The focused replay checks all 18 target witness sets on nine profiles, including three strict size comparisons. [Comparison proof](research/hamiltonian_ports/SatCyclePrefixDominance.lean) · [Verification receipt](results/sat-cycle-prefix-dominance-lean.json).

## Reviewed TSP fallbacks and their complete parameter maps

Let V be the final UHC graph order before H05. The three incoming fallbacks produce complete symmetric unsigned TSP with

```
n_v_t = V, m_e_t = V(V-1)/2, b_w_t = 2, B_t = V
b_B_t = max(1,bit_length(V))
integer_payload_bits_t = V(V-1) + b_B_t
tour_sum_bound_t = 3V.
```

For SAT/3-SAT via H06, V=0 if an empty clause is present; V=3 if n=m=0; V=9n+3 for m=0,n>0; otherwise V=9n+126L-96m+51. For DHC via H02, V=0 for v<2, otherwise V=3v. Witness maps and the fixed tour conventions compose without extra factors.

The outgoing [T01 bit-aware TSP->SAT/3-SAT primitive](TSP_SAT.md) is now implemented, with unique functional auxiliaries. TSP->DHC and TSP->UHC reuse T01-sat followed by H03/H06. Complete source-to-final formulas are in routes.json and TSP_SAT.md. End-to-end graph enumeration is deliberately bounded; larger numerical cases inherit the independently tested primitive bijections. These generic graph fallbacks can be large and are not claimed smallest known. Uniform-cost, vacuous-budget and zero-slack numerical cases merit additional direct scenario shortcuts; no global best-known selection claim is made.

## Technique transfer uses the same graph, with stricter operational obligations

Witness predicates always transport through a bijection, but a compact source state may become a disjunction, a global connectivity constraint or a large boundary relation. Native propagation, explanation size, counting safety and runtime must be derived and measured separately. Transfer through a route can be factored through the same primitive gadget interfaces, retaining shared expressions rather than expanding every path into a new bespoke algorithm.

See [TECHNIQUE_TRANSFER.md](TECHNIQUE_TRANSFER.md), [the 91-technique directional ledger](TRANSFER_LEDGER.md), and [the Rubin component audit](RUBIN_AUDIT.md). The study aims for shared native reasoning mechanisms, not a claim that all SAT techniques already have equally efficient Hamiltonian implementations or vice versa.


[Lean composition/count laws](formal/NPFormal/Witness.lean) are compiled. Concrete Python primitive proofs and representation adapters remain separate obligations.

## Proved reusable composition layer

The [Lean composition module](formal/NPFormal/Composition.lean) now constructs positive-uniform composition, including an explicit mixed-radix bijection of count tags and evaluation of downstream factors at the actual intermediate instance. [PrivateBlocks](formal/NPFormal/PrivateBlocks.lean) proves decision, exact and uniform gluing under retained-boundary, disjoint-private and sound-projection hypotheses. Its complete product enumeration includes the zero-block and zero-domain cases; uniform recovery requires positive factors. A supplied shared phase adds one factor of two after the private product.

[LayoutCosts](formal/NPFormal/LayoutCosts.lean) proves addition of compatible component lower bounds, with shared overhead once and a simultaneous-attainment condition. This does not infer additive behavior for maximum degree, bit widths or arbitrary routing formulas. Concrete representation/layout adapters and Python refinement are still required. The [post-K=50 hub plan](HUBS.md) uses these laws as reusable interfaces without certifying every hub route optimal.
