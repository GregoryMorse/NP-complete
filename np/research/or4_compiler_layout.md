# Independent OR4 compiler optimality

Research/proof date: 2026-11-04. This closes a concrete compiler class, not unrestricted SAT-to-3SAT optimality or the k=50 grid.

## Quantified class and parameter maps

The source has n declared variables and m raw clauses of length four. For each clause, a replacement template has four independent retained ports, h_i declared private bits, and raw clauses of width at most three. Its contract must hold on all sixteen port valuations before signed source wiring. Source ports may subsequently alias; the emitted raw rows and literal occurrences are retained. Helpers cannot be shared across blocks. Cross-clause constraints, simplification, arbitrary witness recoding and other global algorithms are outside the class.

For local clause counts M_i and occurrence counts L_i, the actual flattened destination has

```text
N = n + sum_i h_i
M = sum_i M_i
L = sum_i L_i
k <= 3.
```

There is no hidden source-validity predicate in the destination. These are proved statistics of emitted CNF rows, rather than assumptions about an abstract cost vector. Signed wiring preserves raw slots even with repeated or opposite literals.

The simultaneous optima within this class are:

| Contract | N | M | L | Count convention |
|---|---:|---:|---:|---|
| Decision | n+m | 2m | 6m | Nonuniform positive fibers; no fixed divisor is asserted |
| Exact | n+m | 4m | 10m | One target extension per source model |
| Strict uniform division | n+m+1 | 4m | 10m | A factor of two attained by one global free bit |

The strict class also permits r declared global unused bits and arbitrary positive local factors q_i. Its factor is `2^r * product_i q_i`; strict means this is greater than one. Its lower bound covers every positive local factor and every helper count. The matching upper construction uses q_i=1 and r=1. It does not claim that the same size attains every prescribed divisor.

At m=0 the exact/decision output has n variables and no rows, and strict padding has n+1 variables. Declared unused source bits remain counted. Strict padding is dominated by the exact construction on instance size. It is retained as an optimality/count-contract witness, not added to the production Pareto portfolio as a supposedly smaller alternative.

## Reusable allocation and semantics

[PrivateLayout.lean](../formal/NPFormal/PrivateLayout.lean) allocates source coordinates first, followed by disjoint contiguous private blocks. Its generic structural allocator orders private blocks from the last block to the first. It includes zero blocks and zero-sized blocks without default coordinates or phantom assignments. `private_index_injective` proves coordinate separation. `source_read`, `helper_read` and both assignment inverse laws prove the concrete wiring.

`emit_semantics` identifies the ordinary flattened CNF predicate with the conjunction of the local block predicates. `modelsEquiv` proves both inverse maps between actual target models and the private-block witness layout. `uniform` transports local fiber bijections into an ordinary target/source/tag bijection; `decision` transports the weaker positive-existence contract. `emit_clauses`, `emit_occurrences` and `emit_width` prove the exact parameter decomposition and width bound. This layer is reusable beyond OR4; a different family still has to prove its local contracts and parameter meanings.

[FlatPadding.lean](../formal/NPFormal/FlatPadding.lean) handles the existing natural-ID CNF representation. Declaring one extra final bit changes no old variable IDs or rows. `witnesses` and `count_factor` prove the actual target/model-times-Bool bijection and count doubling, including an empty or unsatisfiable model space.

## Concrete forward compiler and lower bounds

[OR4Compiler.lean](../formal/NPFormal/OR4Compiler.lean) specializes the already verified forward-ID `FlatCompiler`. Its parameter theorem proves `N=n+m, M=4m, L=10m`, width at most three, and every ID in range. The pre-existing `FiniteModels.compilerEquiv` and `compiled_count` provide the exact ordinary-model bijection and count equality for every typed formula. `strictWitnesses`, `strict_count` and `strict_parameters` connect this same concrete compiler to one global free tag.

The generic reverse-order allocator and production forward-order compiler have separate proved semantics and statistics. No unproved assertion that their physical IDs are identical is used. `competitor_parameters` gives the actual signed-wiring competitor's row/occurrence totals. `exact_optimal_in_class` compares those totals with the concrete forward compiler.

Local retained-port bounds give h_i>=1, M_i>=4 and L_i>=10 for every positive uniform factor. Summing gives the exact class lower bound. Decision bounds give h_i>=1, M_i>=2 and L_i>=6; `decision_compiler_parameters` attains these with the classical split gadget, and `decision_semantics` proves correctness for arbitrary signed source wiring.

For strict uniform division, suppose the total helper overhead were at most m. Every block already needs one helper, forcing r=0 and every h_i=1. The local strict-helper theorem then forces every q_i=1. The global factor is one, a contradiction. Thus at least m+1 helper/free coordinates are necessary. `strict_helper_lower` and `strict_optimal_in_class` prove this argument in Lean. Adding a free bit per block instead would use n+2m variables and is larger whenever m>1.

## Independent validation and scope

[LayoutFixtures.lean](../formal/LayoutFixtures.lean) and [check_layouts.py](../formal/check_layouts.py) compare 441 layouts on every one of their 8,512 assignments. They check heterogeneous block sizes, zero/empty blocks, empty rows, raw repeated/opposite literals, exact coordinate allocation, both assignment inverse laws, ordinary-model reconstruction, and exact M/L totals. All 3,750 valid model bridges are checked. The three OR4 decision profiles have fibers one and 2^m, and strictly more total models than the source. Exact profiles retain 15 models; local-division profiles have 15*2^m. Two profiles explicitly check the size saving from one shared division bit.

Eight concrete forward-compiler profiles add 606 source/exact/strict assignment comparisons and 164 valid witness comparisons. Cases include no variables, no clauses, free source variables, repeated literals, a tautology, contradictory clauses, a signed clause pair and all four binary clauses padded to width four. The independent checker compares emitted rows and exact encoders with the actual Python reduction. Every strict target assignment and every source/tag pair is checked, including unsatisfiable cases.

The validator also has eight corruption checks: overlapping coordinates, a changed emitted sign, an incorrect assignment inverse, a missing target assignment, a false additive cost, a wrong global tag, duplicated source/tag images and an omitted empty-layout profile. Every corrupted fixture must be rejected; a success report cannot silently omit these boundary checks.

No new mathematical novelty is claimed for private allocation, the classical split gadget, free-bit padding or additive lower-bound transport. This is formal closure and reusable infrastructure under RR002/RR006. Whole-instance isolated recoding, recursive OR-k assembly, graph/arithmetic adapters, full Pareto review, machine-runtime refinement and the remaining k=50 obligations are still open.
