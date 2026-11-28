# Ranks 6–10: binary ILP, vertex subsets, exact cover

K=10 completion snapshot, 2026-10-27. **The ten-domain subsquare has ordinary parsimonious coverage in all 100 cells:** 43 direct cells, 51 explicit composed fallbacks, six generic identities. At that milestone the registry had 61 primitive variants (49 bijective, 12 decision-only). The current K=12 registry is described in [SET_COVER.md](SET_COVER.md). Global best-known size optimality and competition-level performance are still open.

[Implementation](classic.py), [independent arithmetic](classic_sizes.py), [formula ledger](REDUCTION_FORMULAS.md), [route programs](routes.json), [tests](tests/test_classic.py).

## Relations and solvers

| Rank / relation | Instance and complete witness | Native deterministic method |
|---|---|---|
| 6 / `binary-ilp` | Dense signed integer A and RHS, n Boolean variables; accept Ax≤rhs. Explicit two's-complement widths b_A,b_rhs. | Row minimum bounds, forced Boolean choices, weighted branching; memoized residual budgets for counting, with free-suffix aggregation. |
| 7 / `vertex-cover` | Simple undirected graph and signed k; all membership vectors covering every edge with size≤k. | Search independent complements using bitsets, disjoint branches, cardinality and greedy coloring bounds; memoized counts. |
| 8 / `independent-set` | Same graph interface; all independent membership vectors of size≥k. | Bitset include/exclude, greedy coloring of the compatibility graph, residual cache, binomial sums for edgeless residuals. |
| 9 / `clique` | All clique membership vectors of size≥k. | Same search with nonedges as conflicts; avoids constructing the complement for native search. |
| 10 / `exact-cover` | Universe 0…u−1 and **indexed** sets; Boolean selection vector covers each element exactly once. Equal sets remain distinct. Empty sets are independent free choices. | Algorithm X with minimum-support column, bitset row conflicts, memoized residual counts. This is not a linked-list DLX implementation. |

The independent oracle enumerates Boolean vectors and applies only the relation predicate. `native_models`, `solve`, and `count` share these witness conventions. These are readable implementations of established techniques, not assertions of new algorithms or state-of-the-art speed. The native counting API aggregates 100 unconstrained variables/empty rows as 2^100 without enumerating them.

## Direct witness bijections

**L01, SAT/3SAT→binary ILP.** For each raw clause Cj set
`A[j,i]=occ(-i,Cj)-occ(i,Cj)`, `rhs[j]=negative_occurrences(Cj)-1`.
The inequality is exactly the clause predicate. The n-bit witness is unchanged. Repeated literals, tautologies, duplicate clauses and empty clauses retain this equivalence; declared unused variables remain. Output n and m equal source n,m; nonzeros and minimal signed widths are calculated from those explicit coefficients. Dense integer payload is `n*m*b_A+m*b_rhs`, excluding headers.

**L02, ILP→SAT/3SAT.** Replace each negative coefficient a*x by `|a|*(1-x)-|a|`. For row j let `Cj=sum|a|`, `Tj=rhs+sum_negative|a|`. Tj<0 makes the entire instance false; Tj≥Cj makes this row vacuous. An active row has qj nonzero terms and Wj=bit_length(Cj). Functional binary adders and a constant comparator encode its weighted literals. There is one shared fixed-false variable iff any row is active. All gates use iff definitions, including discarded carry outputs. Accumulator width cannot overflow because every partial nonnegative sum is ≤Cj<2^Wj.

Let `A=sum_active qj*Wj`, `G=sum_active(Wj-1)`, `Z=sum_active(Wj-popcount(Tj))`, δ=int(any active). Unless a row is immediately impossible:
`n'=n+δ+5A+G`, `m'=δ+17A+3G+Z`, `L'=δ+45A+7G+2Z`; actual width is three when active and zero otherwise. Each original assignment has one full auxiliary extension. An immediate contradiction is n'=0,m'=1,L'=0. No active rows yields CNF(n,[]) with every free choice retained. Construction depends polynomially on **binary coefficient widths**, not on coefficient magnitudes in unary.

**V01, all six directions among vertex cover, independent set and clique.** Complement the graph iff exactly one domain is clique, so e'=choose(v,2)−e in that case and e'=e otherwise. Complement the membership vector and change k to v−k iff exactly one domain is vertex cover. These operations are mutual inverses, including v=0 and k outside [0,v]. Graph complementation can require Θ(v²) output edges; this is an explicit size cost, not hidden constant-time work.

**V02, each vertex-subset domain→SAT/3SAT.** Use positive binary edge clauses for cover, negative edge clauses for independent set, and negative nonedge clauses for clique. For cover bound the number of selected vertices by B=k; otherwise bound unselected vertices by B=v−k. B<0 is false. B≥v omits arithmetic. Otherwise W=bit_length(v), A=vW, G=W−1, Z=W−popcount(B), δ=1; add the L02 circuit counts to q binary clauses, where q=e or choose(v,2)−e as appropriate. Thus `n'=v+δ+5A+G`, `m'=q+δ+17A+3G+Z`, `L'=2q+δ+45A+7G+2Z`. No guessed counter bits are allowed.

**V03/V03U, each vertex-subset domain to ILP.** Emit conflict inequalities and an optional cardinality row with a counted Boolean variable complement. V03 selects the payload form; V03U retains the unit-RHS field scenario. Both have full ordinary witness inverses and exact counts. Unresolved rows have N=v, M=q+A and nnz=2q+Av; exact signed fields depend on the chosen mask and inside/outside conflict counts. Proved constant boundary cases use zero variables. The former compact identity and literal-row maps remain unregistered references. The default never increases their dense payload; the unit mode has both fields at most two bits. [All formulas, Pareto results and scope](SUBSET_POLARITY.md).

**S01, 3SAT→independent set.** Normalize literal repetitions, tautologies and duplicate clauses, retaining the declared variable universe. Each variable has a two-vertex truth block. Each clause has a clique whose vertices are its complete satisfying assignments to its distinct variables. Connect a clause-tuple vertex to every inconsistent variable-value vertex. Require n+q selected vertices, the number of blocks. No independent set can exceed one vertex per block, so every valid witness selects exactly one per block. Its local tuples must be precisely the restrictions of its variable assignment: **one extension**, rather than a choice of true literal.

For normalized unit/binary/ternary counts u,b,c, `v'=2n+u+3b+7c`, `e'=n+u+9b+42c`, `k'=n+u+b+c`. An empty clause produces the impossible zero-vertex threshold-one instance. This is a baseline local-tuple construction, not a claim that these gadget sizes are best known.

**X01, 3SAT→exact cover.** Make one element per variable, one per clause, and two port elements P(j,i,0/1) per variable-clause incidence. Variable truth row b covers its variable element and every P(j,i,b). A clause's satisfying-tuple row covers its clause element and P(j,i,1−b_i). Exactly covering both ports forces agreement. Every global assignment therefore determines a unique collection of variable rows and clause rows, and conversely. Free variable truth rows may have equal set contents but retain different indices.

Exact output `u'=n+3u+5b+7c`, `t'=2n+u+3b+7c`, `I'=2n+4u+13b+34c`. Maximum row size also depends on maximum normalized variable occurrence count; maximum column frequency is max(2 if n>0,7 if c>0 else 3 if b>0 else 0). No empty output rows. The explicit source normalization statistics are indispensable—raw n,m,k cannot determine these exact values.

**X02, exact cover to SAT or 3-SAT.** Count the distinct stored elements before allocating columns. If one is missing, the target is a single empty clause with zero variables. Otherwise a column of frequency `d` uses either the direct form `(0, 1+choose(d,2), d²)` or, for `d ≥ 4`, the terminal-three form `(d−3, 4d−8, 9d−18)`. The coordinates count helpers, clauses and occurrences. Raw automatic mode chooses the terminal form at `d ≥ 7`, with the direct form breaking the tie at six. In 3-SAT every mode uses the terminal form for `d ≥ 4`. The exact target has `t` plus the summed helpers, the summed clauses and occurrences, and the maximum column width. Empty indexed rows remain free witness bits in the live branch.

**X03, exact cover to binary ILP.** A missing element gives `0 ≤ −1` on zero variables, with one signed RHS bit. In the live branch let `g` count columns of frequency at least two and `J` be their incidence count. A singleton column uses the negative inequality alone. Other columns use both signs. Exact output is `n'=t`, `m'=u+g`, `nnz'=I+J`, and `b_A=b_rhs=1+[g>0]`. The dense payload is `(t+1)(u+g)(1+[g>0])` bits. The codec preserves the indexed row word. These bounds are attained within the separated per-column inequality class. The stored incidence count bounds `u` on the live branch, so even a binary-encoded universe gives polynomial-size outputs. [Proof scope](research/exact_cover_columns/README.md).

## Grid, formulas and quality scope

The sparse backbone closes all 100 ordered cells without 90 separate handwritten gadgets. Identities preserve the complete parameter vector. Every composed route records a sequence of complete parameter maps; each stage is checked against its actual emitted instance. Five older routes additionally have flattened source-to-final formulas. New routes use exact functional substitution with source-dependent row/arity/frequency statistics. This is an exact algorithmic formula, not a claim that a closed polynomial in n,m,k alone exists for every structural normalization. [Composition policy](COMPOSITION.md).

Automatic path discovery is a deterministic baseline, with review limited to registered direct competitors. It does **not** establish the user's eventual best-known efficiency frontier. Literature comparisons, optimized arithmetic encodings and smaller SAT gadgets remain work items. No claim that our local-tuple gadgets are novel is made. The raw labeled-coloring obstruction still applies when that future rank arrives.

## Finite verification scope

Tests compare complete source and target witness sets, not only decisions or counts, and check both inverse identities plus every destination parameter field:

- 279 single signed ILP rows: n≤2, coefficients −2…2, RHS −4…4; 80 seeded interacting row systems; a 128-bit coefficient case.
- Raw SAT literal repetitions/tautologies/duplicate clauses/empties; all eight signed ternary clauses together; no-clause and unused-variable cases.
- 1,539 graph/k/domain fixtures: all undirected graphs v≤4 and k=−1…v+1, all three subset domains; both native solving and direct conversions.
- All 522 normalized clause-subset formulas through two variables and all 256 subsets of the eight full-width ternary clauses, for both local-tuple gadgets. Raw normalization fixtures are additional.
- 377 indexed exact-cover systems: u≤2,t≤4, including repetitions and empty rows; every SAT/3SAT encoding. Column frequencies through ten exercise all strategy crossover boundaries.
- A 512-bit universe with repeated and high-index incidences for every registered Exact Cover SAT and ILP mode. The sparse branch is false and both witness sets are empty.
- All 100 grid cells on two rounds of constant boundary fixtures. Some old HC/TSP fixtures are false in both rounds because those raw empty domains have no witness. Larger end-to-end endpoint enumeration is not claimed; universal composition arguments reuse the independently counted primitive maps.

The separate [linear transfer](linear_transfer.py) checks row-bound explanations on every partial assignment of small signed rows, and preserves full host model sets under signed renaming, extra clauses/free variables and several schedules. These are finite correctness checks plus written general arguments, not Lean proofs.

```python
from np.classic import BinaryILP, count, solve
from np.registry import build_reduction
from np.routing import build_route
p = BinaryILP(2, ((1, -1),), (0,))
assert count(p) == 3
r = build_reduction('L02-3sat', p)
w = solve(p)
assert r.decode(r.encode(w)) == w
```

The [current ledger](STATUS.md) distinguishes the full Python runtime snapshot from subsequent formal and focused proof audits. [Full run and source hashes](results/verification.json).


## Graph-subset dualities (2026-11-04)

All six direct clique/independent-set/vertex-cover maps now have arbitrary-size ordinary Boolean-subset bijections, finite count equality and full destination vectors for every signed threshold. Shared graph-complement cardinality, positive signed/common-field width minima and subtraction bit growth are proved. Retained-vertex/same-threshold format minima are separate from the stronger fixed-codec theorem: a graph independent of k, fixed labels/converter/bound map and pointwise correctness for all signed k force every offdiagonal adjacency bit. This proves matching edge counts and minimum fields in that class. Candidate witness inverses and factor-one uniqueness on positive instances are proved. Aggregate counts, a restrictive single threshold, alternate codecs, extra vertices and decision-only existence equivalence do not satisfy that class. [Statement, boundaries and limits](SUBSET_DUALITY.md). Subset ILP closure is recorded below; arithmetic CNF and native mutable-state refinements remain open.


## Direct subset-to-ILP closure (2026-11-04)

All three base subset-to-ILP maps now have actual integer-matrix semantics, both ordinary witness inverses, exact counts and complete piecewise destination vectors in Lean. Shared signed sums, field folds, unordered constraints and empty/singleton resolution close the compact and literal-reference forms. Proved impossible/unique cases use globally minimal false/true target formats; vacuous cardinality rows are removed. The compact identity-row base is simultaneously no larger than its literal reference in variables, rows, nonzeros, both signed widths and dense payload. General row minima, alternate Boolean codecs, sparse formats, arithmetic CNF and native solver refinement remain open. [Statements, exact formulas and tests](SUBSET_ILP.md). These component results do not close whole-grid optimality.


## Boolean ILP polarity and field-frontier closure (2026-11-04)

All six registered V03/V03U maps now have ordinary witness/count proofs and complete destination vectors under Boolean variable complementation. Shared proofs cover arbitrary masks and signed ILPs, exact fields from conflict-shape statistics, a one-bit RHS/graph-witness equivalence, matching conditional fixed-row minima, the complete cardinality-only field frontier and its dense-payload minimum. The actual default never increases reference dense payload; the unit mode has both fields at most two bits for every source. The prefix choice can miss an existing better mask, retained as a positive control. Other matrices/codecs, strict-factor minima, sparse formats, machine runtime and full-grid closure remain open. [Proofs, cases and exact formulas](SUBSET_POLARITY.md).

## Clausal ILP frontend follow-up (2026-11-05)

The L02 encoders now send exactly clausal rows directly to raw/3-CNF, preserve every free source bit and reserve arithmetic for the remaining rows. L02P-sat retains the direct prefix-to-SAT maximum-width scenario; arithmetic is an unregistered test reference. [Recognition, exact formulas, proof scope and boundary tests](ILP_CNF.md). The historical ranks-6-10 snapshot above is unchanged; current registry/test counts are in STATUS.md.
