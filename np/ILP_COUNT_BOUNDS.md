# Isolated OR counts and minimum dense Boolean ILP formats

Snapshot: 2026-11-05. [ILPCountBounds](formal/NPFormal/ILPCountBounds.lean)
proves coordinate minima over arbitrary finite signed integer matrices, under
the ordinary Boolean-vector counting convention. This is an isolated OR family
result. It does not close arbitrary CNF/ILP transformations or the k=50 grid.

## Format and matching constructions

Let k>=2 be OR arity and S=2^k-1. Every competitor has N Boolean variables, M
integer inequalities A*x<=b, positive common two-complement field widths a,r,
and ordinary model count S*q for a positive integer q. Coefficients, RHS values,
rows, codecs and declared variables are otherwise unrestricted. Dense payload
is N*M*a+M*r; other serialization conventions are separate classes.

| Count contract | Attained N | M | a | r | Dense payload |
|---|---:|---:|---:|---:|---:|
| Exact, q=1 | k | 1 | 1 | 1 | k+1 |
| Strict division, some q>1 | k+1 | 1 | 1 | 1 | k+2 |

The exact target is -sum(x_i)<=-1. One-bit signed fields represent -1 and 0.
The strict target adds one unused Boolean column, attaining q=2. Both have k
nonzeros, but a general nonzero-count lower bound is **not proved**. The table
claims only the five listed coordinate minima. Both actual ordinary witness
inverse maps, target counts and parameter vectors are checked by Lean.

The strict construction is larger than the exact construction. It remains an
unregistered strict-contract reference, rather than a useful Pareto alternative.

## Lower-bound argument

1. A target has at most 2^N ordinary Boolean models. Since S>2^(k-1), every
   positive multiplier requires N>=k. Since 2S>2^k, q>1 requires N>=k+1.
2. A row-free target has exactly 2^N models. The odd integer S>1 cannot multiply
   any integer to a power of two. `odd_factor_power` proves this by repeatedly
   removing a factor two; no primality assumption or bounded search is used.
   Consequently M>=1 for every positive q.
3. Positive fields have a,r>=1. Thus payload>=N+1, giving k+1 exactly and k+2
   for strict division. The displayed rows attain each bound simultaneously.

This count obstruction applies to every finite matrix in the stated format,
including repeated/empty rows, free variables and arbitrarily wide coefficients.
It does not establish a minimum for sparse formats or the nonzero coordinate.

## Decision, boundaries and the registered frontend

For positive arity, isolated OR is satisfiable. `decision_equivalent` proves
decision elimination to the zero-variable true ILP, whose constant format is
globally minimal by `BinaryILP.true_format_minimum`. At k>=2 its count is one,
different from S. This decision-only map does not satisfy the count-recovery
contract. The exact and strict maps have S and 2S models on the same source.

Arity zero is unsatisfiable; arity one has a unique model. The general exact and
tagged row references still have their proved counts, but the table is asserted
only for k>=2. Registered compact boundary handling already uses the smaller
false/unique formats where applicable.

[SubsetOR](formal/NPFormal/SubsetOR.lean) connects edgeless independent set at
threshold one to ordinary OR witnesses for every n. It proves the actual
registered payload output's count 2^n-1, including n=0/1 compact boundaries.
For n>=2 it proves equality with the ordinary negative-cardinality row and
attainment of the N/M/field/payload minimum against every positive multiplier.
The graph threshold is one; n is OR arity in this adapter. This is a proved
source regime, not optimality of V03 on every graph.

## Checked evidence

[CheckedFixtures](formal/CheckedFixtures.lean) enumerates arities 0 through 9:
1,023 source worlds, 1,023 exact-target worlds and 2,046 strict-target worlds.
It checks all 1,013 accepted source models and 2,026 strict target/tag inverses.
[The independent checker](formal/check_checked.py) verifies the actual matrices,
minimal fields, payloads, all worlds and both inverse directions. Its mutation
suite rejects missing worlds, wrong coefficients/fields, a nonfree tag column,
forged payloads and broken source/tag inverses. Python tests additionally compare
the raw and registered cardinality frontends, including boundary counts.

[Formal evidence](formal/verification.json), [runtime evidence](results/verification.json),
[scope ledger](optimality_atlas.json). These elementary counting and field-format
arguments carry no mathematical novelty claim. Machine time, general compiler
refinement and the remaining grid obligations are separate.
