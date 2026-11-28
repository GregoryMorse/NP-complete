# Clausal rows before arithmetic CNF

Snapshot: 2026-11-14. `L02-sat` and `L02-3sat` now recognize ordinary integer rows that are exactly one clause, and emit that clause directly. Other active rows use a seeded accumulator with specialized modular word endpoints. The old full-cell loop remains the arithmetic comparison reference. `L02P-sat` emits the same direct prefix form into the ordinary SAT domain, retaining its smaller maximum-width scenario beside the raw clause form. Arithmetic remains an unregistered comparison reference in both modes: the direct prefix form is no larger in N/M/L/maximum-width. Exact counting, native performance and whole-formula optimality are separate claims.

## Complete row test

For `sum(a_i*x_i)<=b`, set `w_i=abs(a_i)`, `P=sum(max(a_i,0))`, `d=P-b`, and `T=sum(w_i)`. The equivalent positive-weight condition is `sum(w_i*l_i)>=d`, with `l_i=x_i` for a negative coefficient and `not x_i` for a positive coefficient. Zero coefficients have no support.

- `d<=0`: omit the vacuous row, retaining all declared free variables.
- `d>T`: the instance is false; output zero variables and one empty clause.
- Otherwise, let `H={i:w_i>=d}` and `L_light=sum(w_i for i outside H)`. The row is one clause exactly when `L_light<d`; emit `OR(l_i for i in H)`.
- Remaining rows use arithmetic. They are not silently approximated or admitted as clausal.

The test takes a constant number of passes over each dense row, with exact integer arithmetic polynomial in the source bit length. It never searches assignments or candidate gadgets.

Any true heavy literal reaches the threshold; with all heavy literals false, the remaining contribution is at most `L_light`. Conversely, singleton assignments force precisely the heavy support. The all-light assignment forces `L_light<d`. For an arbitrary signed competing clause, the all-false normalized assignment excludes every negative literal; repetitions cannot remove required support. Thus the emitted clause has the minimum occurrence count **among single ordinary clauses on the same declared variable domain**, with exact pointwise row equivalence. This is not an optimum over arbitrary multi-clause encodings, extra variables, variable elimination or different witness codecs. A forced unit can be encoded with fewer declared variables after reconstruction, so retaining all source variables is not labeled globally optimal.

## Exact destination formulas

Let A be the arithmetic rows and C the direct clauses. For j in A, put `q_j=nnz(row_j)`, `C_j=sum(abs(a_ji))`, `W_j=bit_length(C_j)`, `B_j=b_j+sum(-a_ji for a_ji<0)`, and `Z_j=W_j-popcount(B_j)`. Such rows satisfy `0<=B_j<C_j`. Put

Default: `A_sum=sum_A((q_j-1)*W_j)`, `T_add=sum_A(q_j-1)`. Arithmetic reference: `A_sum=sum_A(q_j*W_j)`, `T_add=0`. In either case, `G=sum_A(W_j-1)`, `Z=sum_A(Z_j)`, `delta=int(A is nonempty)`, `c=|C|`, `H_sum=sum_C(h_j)`.

For width-three mode, `S=sum_C(max(h_j-3,0))`; raw mode uses `S=0`. Unless a false row resolves the whole instance:

| Destination coordinate | Exact expression |
|---|---|
| N, declared variables / witness bits | `n+delta+3*A_sum-2*T_add+G+S` |
| M, clauses | `delta+10*A_sum-6*T_add+3*G+Z+c+3*S` |
| L, literal occurrences | `delta+30*A_sum-20*T_add+7*G+2*Z+H_sum+6*S` |
| Maximum width | `max(3 if A is nonempty else 0, max_C(min(h_j,3) in width-three mode, h_j raw), default 0)` |
| Variable-ID width | `max(1,bit_length(N))` |
| Declared width bound | `None`, as in the existing circuit representation |

The false branch has `(N,M,L,k)=(0,1,0,0)`. With no active rows, `(N,M,L,k)=(n,0,0,0)` and there are exactly `2^n` models. These formulas cover mixed rows and both available modes; they are computed before target allocation by an independent predictor. [Machine-readable formulas](reduction_formulas.json).

For a recognized clause of h>=1 literals, the direct local cost is `(S_h,1+3*S_h,h+6*S_h)`. The unseeded reference arithmetic row costs `(3*q*W+W-1,10*q*W+3*(W-1)+Z,30*q*W+7*(W-1)+2*Z)`, excluding its shared constant. Since h<=q and W>=1, direct emission is no larger in all three additive coordinates. A shared false constant is charged once, only when arithmetic remains. The additive bound does not compare maximum width in raw mode, propagation, machine runtime or all possible encoders.

## Count and Lean scope

The raw, prefix-to-SAT and 3-CNF encoders preserve ordinary model counts. Source bits remain the first n target bits; direct raw clauses allocate no helpers. Width-three prefixes use full OR equivalences. Arithmetic and prefix gates have deterministic source-image evaluation; the decoder keeps the source prefix. No artificial multiplicity is introduced; a separate strictly larger division form would be dominated here. Bijections also give decision preservation.

The compiled Lean modules prove:

- [RowNormalization](formal/NPFormal/RowNormalization.lean): signed sums, both normalization conventions and their exact algebra under arbitrary variable complementation.
- [WeightedClause](formal/NPFormal/WeightedClause.lean) and [RowClauseBridge](formal/NPFormal/RowClauseBridge.lean): complete recognition, arbitrary signed/repeated-clause occurrence minima, actual finite CNF literals and conjunctions, ordinary witness inverses and exact raw parameters.
- [ClausalFrontend](formal/NPFormal/ClausalFrontend.lean): checked admission, false compaction, ordinary witness/count maps, exact prefix compilation and parameters. Its supported class is **an instance with a provably impossible row, or one whose every row is clausal/vacuous**. The general mixed arithmetic fallback is outside this older restricted theorem and is covered by `ModularILP` and the generic `ILPBackend` below.
- [OrdinaryCNF](formal/NPFormal/OrdinaryCNF.lean): a reusable bridge between ordinary finite CNF witnesses and counted flattened models.
- [WeightedRowCosts](formal/NPFormal/WeightedRowCosts.lean): the local cost comparison and reuse of additive layout dominance, with explicit h/q/W premises. The actual full-constructor comparison is now proved in `ILPSizeBounds`, including shared overhead and shortcuts; raw width remains separate.

The Python interpreter itself is not formally verified. Current source-hashed evidence is [formal/verification.json](formal/verification.json). Independent fixtures cover every coefficient row in -3..3 through four variables and every threshold from below its minimum to above its maximum: 26,811 rows and 402,345 full worlds. The two normalization sums add 804,690 integer-value comparisons. There are 822 conjunction profiles, including all 522 tiny normalized CNFs, empty/free/contradictory/repeated rows, 128-bit coefficients and OR clauses through eight ports. Twenty profiles with a genuine arithmetic row are explicitly unsupported; false rows resolve even in the presence of an arithmetic row. Supported source/raw/3-CNF full worlds and both typed inverse laws are checked. Deliberate corruptions include normalization, signs, admission, omitted free coordinates, helper allocation, ordinary codecs, truth tables and row costs.

Six Python test methods additionally cover all eight-clause subsets, raw repeated/tautological CNF-to-ILP roundtrips, complete small target truth tables, mixed seeded instances, reference costs and constructor/search independence. Fifteen [portable cases](fixtures/weighted_rows.json) have independently checked model counts. For OR3, raw `(N,M,L)` falls from `(23,65,190)` to `(3,1,3)` on the same seven-model source. For the two-variable edge row, `(16,45,130)` becomes `(2,1,2)` on the same three-model source. These are improvements over the project's previous circuit baseline, not claims of mathematical novelty or benchmark speedups.

## Prior work and next shared layer

[P101-P103](PAPERS.md) record PB irrelevance, mixed PB-to-SAT encodings and PBIP proof translation. The arguments here are elementary PB normalization/saturation and single-clause semantics; originality relative to prior formal libraries remains unestablished. No external implementation was copied.

Functional gate programs, repeated weighted sums, comparison and the complete mixed-row layout are now proved below. Endpoint specialization is now promoted into the default. Next analyze further constant/alias contexts and connect remaining family frontends without widening the scoped bounds. Full k=50 and global transformation optimality remain open.

## Complete mixed frontend and reference comparison (2026-11-14)

[ILPBackend](formal/NPFormal/ILPBackend.lean) covers **every finite signed binary ILP** once for every admitted row backend. [ModularILP](formal/NPFormal/ModularILP.lean) is the clause-recognizing seeded modular default; [ILPFrontend](formal/NPFormal/ILPFrontend.lean) retains the previous full-cell reference API. Both raw and prefix-three outputs have ordinary count/witness proofs. [ArithmeticRow](formal/NPFormal/ArithmeticRow.lean) proves the signed integer normalization and sufficient chosen width. [WeightedWords](formal/NPFormal/WeightedWords.lean) and [WeightedRows](formal/NPFormal/WeightedRows.lean) prove repeated coefficient-masked word additions and comparison, with no overflow. [MixedBlocks](formal/NPFormal/MixedBlocks.lean), [ClausePrograms](formal/NPFormal/ClausePrograms.lean) and [HybridCompiler](formal/NPFormal/HybridCompiler.lean) preserve actual row/gate order and allocate one shared false constant only when arithmetic remains. Guarded composition and prefix clauses are reusable outside ILP.

The displayed default N/M/L formulas are `ModularILPCosts.grouped_parameters`; the reference formulas remain `HybridCompiler.grouped_parameters`. `ModularILP.width_eq` proves the exact maximum-width formula, including zero and impossible branches. Ordinary witness maps satisfy both inverse laws and exact count equality. [OrdinaryPadding](formal/NPFormal/OrdinaryPadding.lean) supplies a generic one-free-bit reference: N increases by one, M/L/width are unchanged and every valid source has exactly two extensions. Divide by two to recover the original count. This strict form is dominated by exact and is retained as proof/test evidence rather than another production frontier entry.

[ModularILP.arithmetic_dominance](formal/NPFormal/ModularILP.lean), reusing [ILPSizeBounds.output_dominance](formal/NPFormal/ILPSizeBounds.lean), proves default N/M/L are no larger than the actual arithmetic-reference output for **every input and either width mode**, including global false compaction, vacuous rows and shared-constant removal. `id_width_dominance` transports the variable bound to the binary ID field. This proves a comparison between these constructors, not optimality among every possible reduction. Raw direct clauses may be wider; the prefix scenario retains that tradeoff.

The [565-case library](testing/ilp_frontend.py), [stored cases](fixtures/circuits/ilp_frontend.json), [typed Lean emitter](formal/ILPFrontendFixtures.lean) and [independent checker](formal/check_ilp_frontend.py) add **4,520 profiles**: 2,916 complete tiny-target profiles, 1,580 larger profiles with complete independently enumerated native target model sets and sampled invalid worlds, and 24 cost-only profiles. They compare 41,728 source worlds, 516,869 target worlds, all 35,316 source/target inverse pairs and native models, actual ordered clauses and whole size vectors. There are 1,856 positive exact/strict pairs and 392 zero pairs; each strict positive count is exactly twice its exact counterpart. Boundary cases include mixed rows in both orders, contradictory/repeated/vacuous rows, no clauses, empty clauses, all eight ternary clauses and each one-clause omission, long clauses, 65/128/129-bit coefficients and 127/128/129-bit variable-ID fields. Huge headers are cost-only and never enumerated. Thirty deliberate corruptions are rejected. Five [Python methods](tests/test_ilp_frontend.py) independently exercise source semantics, every small target model and count recovery. The shared [typed witness fixture helper](formal/NPFormal/Testing/WitnessFixtures.lean) requires a proof that cached encoder data equals the actual witness map.

The original 20 unsupported profiles remain useful negative controls for the older `ClausalFrontend.Supported` API; they do not limit the new `ILPFrontend`. Canonical evidence is [formal/verification.json](formal/verification.json). The Python interpreter, machine-runtime bounds, endpoint/context optimality and remaining grid/family adapters remain separate obligations. No new mathematical construction or performance claim is made.


The new default general rows necessarily have W>=2 and q>=2, proved by
[ArithmeticDomain](formal/NPFormal/ArithmeticDomain.lean). Their local costs are
((3W-2)(q-1)+W-1, (10W-6)(q-1)+3(W-1)+Z,
(30W-20)(q-1)+7(W-1)+2Z). The bound A_sum>=2*T_add justifies all natural-number
subtractions in the grouped formulas. Compared with the same direct-clause
policy and the unseeded reference, each general row saves exactly
(3W+2(q-1),10W+6(q-1),30W+20(q-1)). These are constructor savings; simpler
special-purpose encodings can be smaller. [Complete scope](MODULAR_ILP.md).
