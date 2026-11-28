# Contracts, the growing square, and verification

## The mathematical object is a witness relation

Each problem specification fixes instances X, a finite witness set W(x), and a polynomial-time verifier R(x,w). The decision language asks whether W(x) is nonempty. Search returns one witness, enumeration yields each exactly once, and counting returns |W(x)|. Optimization adds an objective and is not itself an NP decision language.

Universes and identifiers are explicit. Structural complexity bounds treat a declared universe of n variables as part of size n, or require n polynomially bounded in the input length. A binary DIMACS-style header declaring exponentially many unused variables is a compact different encoding: full witnesses would no longer have polynomial length. The laboratory accepts declared n for bookkeeping but does not turn such succinct encodings into a #P-membership theorem.

A graph path witness is a permutation (or a precisely quotiented edge set), not an arbitrary length-v walk. Identical-valued indexed items are separate choices. Clauses and constraints may be normalized only with documented changes to size and witness information. Every symmetry quotient is a new relation.

## Concrete initial interfaces

The current implementation covers the first 25 ranked relations. All models expose size, parameters and accepts. [lab.py](lab.py) dispatches native models, solve, count and bounded independent oracle_models. [K25.md](K25.md) specifies the separate 625-cell exact-variant and raw count-recovery squares, integer widths, constants and multiplicities. Every registered parameter map is checked against construction.

```python
problem = CNF(nvars=4, clauses=((1, 2, 3, 4),))
problem.size                 # CNFSize(variables, clauses, literals)
problem.accepts(assignment)  # verifier for a full tuple of bools
solve(problem)               # witness or None; () is a valid witness
models(problem)              # iterator; no duplicates
count_models(problem)        # arbitrary-precision integer
reduction = cnf_to_3cnf(problem, parsimonious=True)
reduction.target
reduction.predicted_size
reduction.decode(target_witness)
reduction.encode(source_witness)  # present for bijective constructions
audit(reduction)             # bounded independent witness/fiber audit
```

See [model.py](model.py), [reductions.py](reductions.py), [solvers.py](solvers.py), and [verify.py](verify.py). There is no global mutable registry or import-time benchmark execution. The cache in the counter is scoped to one call. Input objects are immutable; solver normalization is private, so raw size accounting stays meaningful.

`Reduction` uses the `WitnessProblem` protocol. `audit_witnesses` takes complete domain enumerations; `audit` is the bounded CNF wrapper. Graph `cycles`, Hamiltonian `paths`, and TSP `tours` are native interfaces. `build_reduction` dispatches one primitive; `build_path`/`build_route` execute explicitly listed compositions and check every intermediate parameter map and witness. Timeout/unknown must remain distinct from UNSAT; these baselines have no timeout and only return after completion.

## Reduction record required before implementation

| Field | Required meaning |
|---|---|
| `id`, version | Stable construction identity; variant and revision separate. |
| Source/target IDs | Exact problem relations, including ordering, labels, symmetry, threshold semantics. |
| Applicability | Preconditions, parameter range, graph class, numeric encoding. |
| Construction | Explicit primitive algorithm or labeled composition; gadget ports, attachment rules, route dependencies. |
| Decision theorem | Completeness and soundness arguments, including no-instances. |
| Witness maps | Decoder; optional encoder; time bounds and validation behavior. |
| Counting contract | Bijective, count-equal without known efficient bijection, factor, weighted/projected, decision-only, unknown, or impossible under these relations. |
| Fiber law | For each source witness, number of target completions; may depend on the witness. Do not assume a constant. |
| Exact size map | Every emitted object count, arithmetic conditions, bit lengths, normalization policy. |
| Construction resources | Time and workspace model, shared versus materialized output, bit versus word operations. |
| Structural effects | Degree, planarity, sparsity, width, weights, parameters, symmetry. |
| Evidence | Primary source and page/lemma; local derivation or independent proof audit; implementation and tests. |
| Optimality status | Derived, nondominated-in-registry, literature-audited-best-known-for-scenario, or lower-bound-certified. |

For arbitrary decision-only reductions, it is enough that existence is preserved and decoded target witnesses are valid if a decoder is provided. A decoder need not reach every source witness. **The current SAT split audit checks surjectivity as an additional construction-specific property**, because both R02 variants promise projection coverage. Generalizing that stronger assertion to every future decision-only reduction would be incorrect.

## Growing k × k schedule

Ranking v1 starts `sat, 3sat, directed-hamiltonian-cycle, undirected-hamiltonian-cycle, tsp, binary-ilp, ...`. After all obligations for the current frontier are met, add the next node in rank order. Increasing k to k+1 adds `2k+1` ordered cells including its identity. A k-square has `k²` ordered cells and `k(k−1)` off-diagonal cells; the number of alternative constructions is larger.

Each cell has separate columns for:

1. Direct decision construction: missing, surveyed, specified, implemented, tested.
2. Counting construction(s): available bijection/factor/etc., source-only claim, unknown, or proved obstruction.
3. Scenario frontier: all currently retained construction alternatives and why each is nondominated.
4. Native solver: specification, baseline, optimized version, verification and benchmark evidence.

**Current user policy (2026-10-28): keep exact witness bijections and useful smaller reductions with proved uniform multiplicity and exact division.** The K=25 expansion requires complete raw count-recovery and explicit normalized-exact views. Factor reductions remain distinct from ordinary bijections; assignment-dependent multiplicities do not qualify for division. Direct and composed records retain every stage map. Competing costs need a scenario comparison, never a shortest-hop optimality claim. [Current contracts](K25.md).

**Current covered matrix, K=5:**

| Source / target | `sat` | `3sat` | DHC | UHC | TSP |
|---|---|---|---|---|---|
| `sat` | R01 | R02P / R02D | H03 / H03D | H06 / H06D | C01 |
| `3sat` | R03 | R01 | H03 / H03D | H06 / H06D | C02 |
| DHC | H01 | H01-3 | H00 | H02 | C03 |
| UHC | H01 | H01-3 | H07 / H04D | H00 | H05 |
| TSP | T01 | T01-3 | C04 | C05 | identity |

In the five-node subsquare above, every cell has a bijection and C01-C05 are explicit compositions. The current full K=25 views are specified in [K25.md](K25.md). Eligibility is distinct from literature optimality and full technique-transfer completion.

H06 emits SAT/3-SAT port gadgets as forced undirected paths. H07 selects one orientation per UHC witness. T01 uses edge-set witnesses and functional binary arithmetic, introducing no correction factor. Their proofs and exact vectors are in [K4.md](K4.md) and [TSP_SAT.md](TSP_SAT.md). Ranks 6-25 are now implemented; see [K25.md](K25.md). `sat` and `3sat` share algorithms but enforce distinct width preconditions. Raw witness-count symmetries can make some future cells impossible; [documented obstructions](PARSIMONY_LIMITS.md) do not silently pass the gate.

A sparse bidirectional backbone can generate logical all-pairs coverage with O(K) primitive edges instead of K(K-1) bespoke implementations. Each new primitive still needs its own semantics and evidence; aliases, restrictions and numerical encodings are not interchangeable automatically. Composed paths inherit mathematical bijections, with separate tests for generic composition, representative endpoints, parameter substitution, and any fused optimization.

## Verification ladder

1. **Specification checks:** reject invalid literals, labels, dimensions, numerical encodings, and malformed witnesses. Define empty instances and thresholds.
2. **Mathematical argument:** prove construction invariants, witness validity, decision equivalence, counting property, size formula, and resource bounds under explicit assumptions. Local derivations remain pending independent review.
3. **Independent oracle:** truth tables, permutations, all subsets, or a separate DP; do not compare only two solvers using the same gadget logic.
4. **Exhaustive bounded instances:** report exact generator grammar, parameter bound, instance count, and target-size cap. Raw duplicates/tautologies and symmetry boundaries get their own families.
5. **Witness-level checks:** validate every returned witness; check no duplicates; compare complete sets. For bijections, check both inverse identities and fiber size one.
6. **Counting checks:** compare original and transformed counts. For decision-only variants check zero iff zero and include at least one explicit unequal-count example. If a factor law is claimed, verify it per instance and check stabilizers.
7. **Metamorphic checks:** relabel variables/vertices, reorder clauses/sets, insert redundant constraints, add free variables, and compare predicted witness/size effects.
8. **Differential/performance checks:** compare independent implementations, transformed solving, native solving, and optionally pinned trusted engines; validate witnesses and certificates.
9. **Counterexample minimization:** minimize variables/vertices/clauses/edges while retaining failure; save a self-contained case and explanation.
10. **Later Lean formalization:** replace finite confidence with machine-checked definitions, theorem proofs, and appropriate connection to executable code.

Boundary value analysis now explicitly includes all 256 subsets of the eight full-width three-variable clauses, with count `8 - number_of_clauses`, plus free-variable and empty-clause variants. All 3,304 normalized three-variable formulas with at most three clauses are also checked. This is not all `2^27` normalized three-variable formulas. In SAT literature, BVA also means bounded variable addition; that separate technique is indexed and has a count-changing regression case.

Test counts do not prove a general theorem or a best-known bound. A count-only equality can also hide an incorrect decoder, which is why fibers and complete witness sets are tested. A solver's incomplete search must never report UNSAT after a resource cutoff.

## Solver preprocessing and counting

Unit propagation fixes forced variables and is counting-safe when assignments are reconstructed. Tautology deletion, duplicate clause deletion, and clause subsumption preserve satisfying assignments over the **unchanged** universe. Pure-literal assignment, existential variable elimination, dominance rules, symmetry breaking, and deleting unused variables generally need reconstruction factors or may change counts nonuniformly.

For independent Boolean components, multiply their counts and multiply by `2^f` for truly unused variables. For Hamiltonian paths/cycles a disconnected residual graph may indicate infeasibility rather than independent components; boundary connectivity states are needed before factorization. Cache keys must include assignments at interfaces, projection sets, weights, and relevant global constraints.

## Lean preparation without pretending Python is formalized

Keep pure instance constructors and verifiers, immutable finite labels, total witness maps with explicit preconditions, and separate solver state. Write lemmas in this order: verifier decidability, construction validity, size map, witness inverse maps, decision equivalence, counting corollary, and polynomial resource bound. Keep raw encodings separate from semantic quotients, especially cycle rotations and color permutations.

A later Lean proof of the mathematical construction does not automatically verify this Python implementation. Choose an extraction/refinement strategy, or explicitly treat Python as an untrusted producer whose output/certificates are independently checked. Solver soundness and completeness, implementation refinement, and runtime formalization are separate obligations.
