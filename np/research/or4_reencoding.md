# Isolated OR4: recoding, guarded compilation and size minima

Research date: 2026-10-29. Candidate RR003/RR004 in [RESEARCH_RESULTS.md](../RESEARCH_RESULTS.md). Novelty is unestablished. The scope is an isolated four-literal clause and width-at-most-three CNF outputs, with unrestricted recoding of its witnesses. These are not retained-port gadgets or whole-grid optimality theorems.

## Construction and three contracts

The positive source `(a OR b OR c OR d)` on four declared bits has 15 models. The target

```
(x1 OR x2) AND (x2 OR x3) AND (x4 OR x5)
```

has 5*3=15 models. The [bounded codec](or4_reencoding.py) maps source numeric codes 1,...,15 to the ordered list of satisfying target codes. Its inverse recovers the source code. Signed source literals are normalized before this map and reconstructed afterwards. Declared free variables outside the component retain their choices.

| Contract on this isolated component | Attained minimum (variables, clauses, occurrences) | Reconstruction |
|---|---|---|
| Decision only | (0,0,0) | Empty conjunction; the component is always satisfiable, and a fixed satisfying source witness can be inserted. Counts are not preserved. |
| Pure witness bijection | (5,3,6) | Explicit 15-to-15 codec |
| Uniform division with integer q>1 | (6,3,6), attained at q=2 | Same clauses plus one unused declared bit; decode the first five bits and retain the last as the count tag |

Strict division is a reference case, dominated by the exact construction. It is not an added portfolio recommendation. The decision result concerns this fixed satisfiable component; it does not eliminate arbitrary shared clauses.

The first four target bits change meaning. Source code 1 is satisfiable, while the same four bits in the target have no extension. Projected fibers are nonuniform. The retained-port exact gadget (5,4,10) remains necessary in its own interface scope; the new codec cannot replace a clause sharing variables with other clauses.

## Size lower bounds: written proof for arbitrary target variable counts

Let F be any width-at-most-three CNF over N declared Boolean variables with exactly 15q models, q a positive integer. Permit signs, repeated literals/clauses, tautologies, units, empty clauses and unused variables. Normalize repeated literals and discard tautologies; this does not increase any coordinate or change the model set. An empty clause makes the count zero and is excluded by the positive-count hypothesis.

**Variables, exact.** Capacity forces N>=4. On four variables, each nontrivial width-at-most-three clause rejects at least two assignments, so the formula has at most 14 models; if no such clause exists it has 16. Therefore 15 models require N>=5.

**Variables, strict division.** If q>1, capacity forces N>=5. At N=5, the only possible positive multiple 15q with q>1 is 30. A nontrivial clause rejects at least four assignments, leaving at most 28 models; an unconstrained formula has 32. Thus N>=6.

**Clauses, all positive q.** Removing unused variables divides the count by a power of two, coprime to 15. For two normalized clauses with widths a,b<=3 and r shared variables, their union has u=a+b-r<=6 variables. On this union the model count is

```
2^u - 2^(u-a) - 2^(u-b) + epsilon,
epsilon=1 if their falsifying assignments are compatible, else 0.
```

When r=0 compatibility is mandatory. Checking a,b=0,...,3 and r=0,...,min(a,b) shows this count is either zero or not divisible by 15. One clause is the special case of two identical clauses; no clauses gives a power of two. Hence M>=3. [The arithmetic cases](../formal/NPFormal/IsolatedOR4.lean) are Lean kernel checked. CNFCubes and OR4Optimality now prove the full semantic bridge and arbitrary-domain three-clause lower bound in Lean. The proof handles raw signed clauses directly, so no unproved normalizer is needed.

**Occurrences, all positive q.** Suppose L<=5. The normalized formula must have at least three nonempty clauses by the preceding bound. It therefore contains a unit: otherwise L>=6. Fix its variable, remove satisfied clauses and remove falsified literals. This is a bijection with a residual width-at-most-three CNF having at most four occurrences. Its used-variable support has at most four variables. Removing unused variables again preserves positive divisibility by 15. The supported formula has at most 16 models, so it must have exactly 15, contradicting the four-variable bound. Hence L>=6.

The displayed constructions attain these bounds simultaneously. This proves the two count-preserving vectors in the table within the stated target class, even if a competing codec has different boundary semantics. It does not establish the optimal cost of a larger component, other widths, serialization, runtime, or a general SAT reduction.

## Independent replay and formal status

[or4_optimality.py](or4_optimality.py) independently enumerates all 27,495 zero/one/two-clause multisets on six declared variables, including empty clauses and duplicate rows, and all 31,943 normalized nonempty-clause multisets with at most five occurrences on five variables. Neither spectrum has a positive multiple of 15. Empty-clause formulas in the second search are immediately contradictory. Support compression covers arbitrary declared universes; the written proof above supplies that mathematical bridge. Saved data: [or4_optimality.json](or4_optimality.json). This exhaustive replay has no floating-point or optimization-solver dependency.

[IsolatedOR4.lean](../formal/NPFormal/IsolatedOR4.lean) proves the explicit valid-code bijection, its lift to four/five-bit vector witnesses, the actual OR/CNF semantics, both counts, and the q=2 product equivalence. [Composition.lean](../formal/NPFormal/Composition.lean) provides reusable predicate restriction and independent-product transport. Kernel-checked arithmetic covers the two-clause width/overlap cases. The complete isolated size-minimum proof is now in OR4Optimality.lean, using CNFCubes and UnitElimination. Both actual typed target witness maps and strict division tags are proved. The whole guarded Python compiler layout remains unrefined.

[Scope tests](../tests/test_optimality_scope.py) check every source/target assignment, every inverse law, invalid witnesses, the exact image and every q=2 fiber. [Component tests](../tests/test_component_recoding.py) independently count all assignments in their finite library.

## Guarded whole-formula compiler

[component_recoding.py](component_recoding.py) exposes an experimental `Reduction` with the existing interface. Select an OR4 row only when its four variables are distinct and every one occurs exactly once in the entire formula. All other clauses use the existing full-iff prefix compiler. The guard is syntactic and conservative, including occurrences in tautologies. No selected variable can occur in another component or residual clause.

Let b be the number of selected rows and s=sum(max(width-3,0)) over the remaining rows. Then

```
N = n+b+s
M = m+2b+3s
L' = L+2b+6s
```

The maximum width is the maximum of: 2 if b>0; each retained row width <=3; and 3 if any residual row is long. An empty list has width zero. The metadata records the complete concrete target parameter vector, including width, declared-width convention, ID bits and witness bits. Each recoded component saves one clause and four occurrences versus the exact prefix compiler, with the same variable count. Construction, encoding and decoding take O(n+L) word operations/storage; bit-level costs include variable-ID widths. Isolation detection does not solve SAT or enumerate witnesses; each codec uses a fixed fifteen-entry table.

Correctness follows by independent-product decomposition of isolated components and the residual formula. Each local codec is a bijection, and the residual prefix encoding uniquely extends its source assignment. Reconstruction restores signed literals and all untouched/free bits. Empty formulas, empty clauses, repeated literals, all eight three-variable clauses, every subset of those clauses, 384 signed/permuted isolated clauses, multiple components and shared-variable guard failures are tested exhaustively within the bounded fixtures. This compiler is experimental and not admitted to the primitive registry or route frontier pending its full layout proof/admission audit.

## Prior art and novelty boundary

Chandran, Gajjala and Meel, [CNFs and DNFs with Exactly k Solutions](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SAT.2025.9), SAT 2025, studies minimum clause/term counts for prescribed model counts. Its Definition 1 and Theorem 3 establish directly relevant prior work, though its objective does not impose our width-three interface. Chakraborty et al., [From Weighted to Unweighted Model Counting](https://ijcai.org/proceedings/2015/103), IJCAI 2015, Section 3, already constructs representative formulas with prescribed counts. Component decomposition and count multiplication are also established techniques. We do not claim these ideas, the fifteen-model formula, or its size minima as previously unpublished. The bounded literature search and remaining comparison work are recorded in the novelty ledger.

The compatibility entry point `recode_isolated_or4` still selects OR4 only. The general `recode_isolated_clauses` now also handles OR5 with the same isolation guard; RR009 records its size formulas, tests and proofs. The unrestricted OR4 exact/strict variable minima are now additionally Lean checked via CNFDensity; the complete isolated M/L support proof is now Lean checked. The guarded whole-instance compiler remains open.
