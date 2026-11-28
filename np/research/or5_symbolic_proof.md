# Isolated OR5: complete size optimum and a symbolic component proof

Snapshot: 2026-11-04. This closes RR009's remaining occurrence obligation within the stated target class. [Lean theorem](../formal/NPFormal/OR5Optimality.lean), [research ledger](../RESEARCH_RESULTS.md). Novelty and priority remain unestablished.

The source is `(x1 OR x2 OR x3 OR x4 OR x5)` on five independent declared bits, with 31 satisfying assignments. Targets are ordinary CNFs of width at most three. Target variables may change meaning completely. Count all assignments to all N declared target bits, including unused bits. Signs, repeated literals/rows, tautologies and empty clauses are allowed.

| Contract | Attained minimum (N,M,L) | Count and reconstruction |
|---|---|---|
| Decision only for this known-satisfiable isolated component | (0,0,0) | Empty conjunction with one model; a fixed satisfying source assignment reconstructs existence |
| Exact witness bijection | (6,4,9) | 31 target models, both witness inverse laws |
| Uniform division, over all integer factors q>1 | (7,4,9) | Attained at q=2, with 62 models and an explicit source-witness/tag bijection |

The exact target is

```text
(!a OR !b) AND (!a OR !c) AND (!a OR !d) AND (b OR !e OR !f).
```

The strict target adds one unused declared bit. These attain all three size coordinates simultaneously. The bounds do not assert attainment at every prescribed q. The strict point is retained as proof evidence; the smaller exact point dominates it in these size coordinates. Binary-only targets, retained source ports, serialized bit costs, runtime and a whole-host compiler have their own scopes.

## Closed lower bounds

For every width-three CNF F with `#F=31q`, q positive, Lean proves `N>=6, M>=4, L>=9`. For q>1 it additionally proves `N>=7`.

The variable bounds follow from the general width-three density gap. The four-clause bound uses exact false-subcube counts, support/Venn signatures, pairwise compatibility of partial assignments and inclusion-exclusion. Tautology removal retains the declared bit domain. Used/free-coordinate compression has a proved model bijection and power-of-two count law, and every compressed coordinate is proved to occur. Thus the clause bound covers arbitrary declared universes and raw clauses.

The remaining four-binary exclusion now has a symbolic proof. Its trusted proof does not enumerate the 6,913,340 normalized four-binary formulas in the earlier independent Python replay.

## Prime-divisor component obstruction

[CNFDisjoint](../formal/NPFormal/CNFDisjoint.lean) splits a formula using a declared coordinate predicate p. The left rows use only p-coordinates and the right rows only complementary coordinates. Provided both coordinate parts are nonempty, it proves a bijection

```text
models(left AND right) <-> models(compressed left) x models(compressed right).
```

Unused declared bits are included in one of the two parts. It follows that the full count is the product of both component counts. Empty row lists and contradictory components are allowed by this product theorem. The nonempty-coordinate prerequisites are explicit; the existing private-block core separately handles empty block domains.

[CNFComponentBounds](../formal/NPFormal/CNFComponentBounds.lean) accepts a prime-modulus residue certificate and a proved clause minimum valid for every positive multiplier. If a positive p-divisible formula split into two components each below that minimum, neither positive component count could be divisible by p. The residue certificate makes each such count coprime to p, contradicting divisibility of their product. The certificate for 31 checks all thirty nonzero residues in the Lean kernel.

Primality matters. The exact OR4 target splits into a two-clause three-variable component with five models and a one-clause two-variable component with three models. Their product is 15, while neither factor is divisible by 15. The independent fixtures retain this counterexample against applying the prime theorem to arbitrary composite moduli.

## Four binary supports must split

Suppose four binary clauses had a positive multiple of 31 models. The general support bound requires at least six used variables. Each row's support has size at most two, so there are at most eight total memberships and at most two repeated memberships beyond the union.

[FourSetCuts](../formal/NPFormal/FourSetCuts.lean) proves that four such supports admit one of the seven nontrivial unordered disjoint cuts: four singleton-versus-triple cuts or three pair-versus-pair cuts. It counts the sixteen possible membership patterns, assigns each shared pattern its exact repetition cost, and checks the resulting small integer budget. The Boolean identities are lifted to arbitrary finite lists through shared summation lemmas. No fixed variable-universe bound is assumed.

Every cut gives two nonempty groups of fewer than four clauses. Their model counts factor, so the prime-divisor component theorem contradicts the already-proved four-clause minimum. This excludes all four-binary targets, including repetitions and tautological rows. A connected four-edge path on five variables is an explicit counterexample to replacing the six-variable premise by five.

## From clauses to occurrences

[UnitElimination](../formal/NPFormal/UnitElimination.lean) proves the residual CNF semantics, witness reconstruction and count tag. With its eliminated bit still declared, a unit step doubles the count and strictly decreases occurrences. Hence positive divisibility by 31 is preserved.

Its generic repeated-unit argument turns a universal four-clause minimum into `L>=8`. If `L=8`, a unit would produce a residual formula below this bound. Positivity excludes empty clauses. Thus all rows have at least two occurrences; the clause bound and total of eight force exactly four rows of exactly two occurrences each. The symbolic four-binary exclusion then rules this out. Therefore `L>=9`.

`OR5Optimality.size_optimum` and `strict_size_optimum` combine these bounds with the existing actual typed target constructions. Exact and strict ordinary-target witness maps are both connected to those constructions through the shared free-bit equivalence. The decision-only empty target has its own correctness and size/count theorem.

## Validation and limits

New independent fixtures check every coordinate partition and pair of normalized component formulas on two and three variables, plus raw repetitions, tautologies, empty formulas/clauses and a composite-modulus counterexample. They enumerate every full source assignment and every component-model pair to check both inverse maps and exact counts. Partition guards include empty coordinate parts and shared-variable rejections. Four-support fixtures include all unordered four-pair supports through eight variables, small empty/singleton supports and the tight five-variable counterexample.

The existing OR5 codecs and 6,913,340-formula replay remain independent evidence. Source hashes, complete fixture inventories and axiom audits are recorded in the formal verification report. The complete isolated optimum does not certify the guarded Python whole-instance compiler, retained-port gadgets, all k=50 routes, or a machine-runtime bound. Those obligations remain in [the closure ledger](../K50_CLOSURE.md).

## Prior-art boundary

Component decomposition and counting are established, including [Sang et al., SAT 2004](https://www.cs.toronto.edu/~fbacchus/Papers/SangetalSAT2004.pdf). Prescribed-count size bounds are studied by [Chandran, Gajjala and Meel, SAT 2025](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SAT.2025.9). A bounded primary-source search and text checks did not establish priority for this width-three optimum or this formal certificate path. The possible contribution is the specific scoped optimum and reusable kernel-checked obstruction; independent review and a fuller prior-art comparison remain required before a novelty claim.
