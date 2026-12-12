# Linear, quadratic and finite-domain constraint family

Ranks **35-38** extend the family program independently of the contiguous ranked prefix. Canonical implementations live in families/linear.py, families/quadratic.py, families/csp.py, transforms/constraints.py and encodings/constraint_sizes.py. Each primitive has an exact parameter vector, a checked witness decoder and an encoder. Global best-known size optimality and competitive performance remain separate research obligations.

## Witness relations and numeric encodings

Pseudo-Boolean SAT accepts full Boolean vectors satisfying explicitly tagged <=, >= or = integer rows. Coefficient and RHS widths are signed two's-complement widths. Empty systems retain all original variable choices. Native solving reuses integer-row interval propagation and cached bound counting after checked row normalization. Negating the smallest representable signed value may increase the destination width.

QUBO accepts every Boolean vector with c+sum a_i*x_i+sum q_ij*x_i*x_j <= B. Pairs are stored once with i<j. Diagonal entries fold into linear coefficients using x_i^2=x_i; duplicate pair coefficients aggregate and zeros disappear. The representation records signed coefficient, constant and budget widths and coordinate payload separately. Native solving uses sound partial lower/upper bounds and exact powers of two when every remaining completion qualifies. This counts threshold-feasible vectors, including nonoptimal vectors.

Finite CSP assigns each variable a label from an explicit finite domain of nonnegative integer labels. Constraints are positive extensional tables. Empty domains and empty tables are false; a zero-arity table containing the empty tuple is true. Duplicate rows are logically redundant. Repeated scope variables are projected after inconsistent rows are removed. Binary CSP is the separately named arity-at-most-two restriction after normalization. Domains are explicit: a huge binary-encoded domain bound is not substituted for an explicit list. Witnesses are label tuples, with unused variables retained.

Native CSP solving converts labels to local ordinal bitsets and uses the shared finite-table support engine. The independent oracle enumerates the product of actual domains, with a cardinality cap rather than confusing a long label with many domain values.

## SAT to pseudo-Boolean rows

For clause C and variable i, A[C,i]=#(-i in C)-#(i in C) and rhs[C]=#negative occurrences-1. The inequality is equivalent to at least one satisfied occurrence. Variables and clauses remain n,m; nonzeros and minimal signed widths follow these actual coefficients, including cancellation in tautologies. Witnesses are identical.

Pseudo-Boolean to binary ILP keeps <= rows, negates >= rows, and emits both signs of equalities. The result keeps $n$ variables and has $m+e$ rows for $e$ equalities. Its nonzero count adds the number of source nonzeros in equality rows. Its two field widths are the minimum signed widths of the expanded coefficient and RHS data. The dense payload is $(m+e)(n b_A+b_{\mathrm{rhs}})$, using the destination widths. The reverse map adds <= tags and retains the declared ILP widths. Both directions preserve the full witness vector. [Signed row proof](research/pseudo_boolean/PseudoBooleanBridge.lean)

Lean also checks the actual SAT and 3SAT coefficient map, including cancellation when the two signs of a variable occur in one clause. The dot product equals the number of negative occurrences minus the number of true literal occurrences. The RHS is the negative count minus one, so the two predicates agree on every assignment. [Clause-to-row proof](research/pseudo_boolean/ClausalPseudoBoolean.lean)

### Exactly-one size minimum

For the isolated equation $\sum_i x_i=1$ on $n\ge2$ labeled Boolean variables, the registered C02 compiler and the all-ones Subset Sum bridge emit the same two inequalities. The exact vector is $(n,2,2n,2,2,4n+4)$ for variables, rows, nonzeros, coefficient bits, RHS bits and dense payload. Lean proves simultaneous minima over all signed dense ILP systems that preserve the full predicate on those labels.

Each row must accept every singleton. A row rejecting the all-zero word has a negative RHS and a negative coefficient in every column. A row rejecting a pair must have two positive coefficients and a positive RHS, so it is distinct from the row rejecting zero. Every coordinate occurs in a pair, so the remaining rows jointly contribute at least (n) nonzeros. The positive coefficients and RHS require at least two signed bits in each field. The registered two opposite inequalities attain the bounds. [Minimum proof](research/pseudo_boolean/CardinalityOne.lean) · [Lean and Python receipt](results/pseudo-boolean-cardinality-one-lean.json)

## Compact SAT to QUBO

P_OR(a,b,z)=a+b+z+ab-2az-2bz is nonnegative on Boolean values and zero exactly when z=a OR b. A clause is folded through prefix gates only; the last two boundary values contribute (1-a)(1-b), so the final output variable is unnecessary. A unit costs 1-a; an empty clause costs 1.

The sum of all penalties is nonnegative. Threshold zero forces every prefix gate to its unique correct value and every clause to be true. Conversely, each satisfying source assignment uniquely determines all gate values. Decode the original n-bit prefix. This is a witness bijection, not merely an argument about the optimum.

For G=sum max(width(C)-2,0), n'=n+G. Signed literals substitute x or 1-x, and coefficients aggregate after Boolean diagonal folding. Exact quadratic counts and widths depend on these cancellations, not n,m,k alone. The independent predictor derives coefficients by local Boolean finite differences: c=f(0), a_i=f(e_i)-f(0), q_ij=f(e_i+e_j)-f(e_i)-f(e_j)+f(0). It evaluates the complementary AND-penalty truth function rather than using the emitted polynomial dictionary.

## QUBO to binary ILP

For each nonzero pair introduce z_ij with z<=x_i, z<=x_j, x_i+x_j-z<=1. These three inequalities uniquely force z=x_i*x_j. Add the objective inequality with RHS B-c. With q nonzero pairs, n'=n+q, m'=3q+1 and nnz'=8q+nnz_linear. Minimal signed widths include actual objective coefficients, gadget coefficients and shifted RHS. Encoding appends the products; decoding discards them. No optimum-only restriction is introduced.

The two-row Fortet encoding uses $-x_i-x_j+2z\le 0$ and $x_i+x_j-z\le 1$. It has the same witness bijection and emits $m'=2q+1$ and $\mathrm{nnz}'=7q+\mathrm{nnz}_{\mathrm{linear}}$. Write $N=n+q$, $A$ for the minimum signed width of the objective coefficients and $B'$ for the minimum signed width of the shifted RHS. When $q>0$, the three-row and two-row coefficient fields are respectively $\max(A,2)$ and $\max(A,3)$, while both RHS fields use $b=\max(B',2)$. When $q=0$, both use $A$ and $B'$. Each dense payload is $m'(N b_A+b)$. [Prior art on binary quadratic linearization](https://link.springer.com/article/10.1007/s10288-020-00460-z) · [Lean size formulas](research/quadratic/QuadraticSizes.lean)

For $q>0$ and $A\ge 3$, the two-row encoding saves $q$ rows and nonzeros at the same field widths. For $q>0$ and $A\le 2$, its dense payload minus the three-row payload equals $N-qb$. The two-row layout can therefore use fewer, equal or more bits. The registered C05 bridge uses three rows per product. The two-row constructor is available as a research reference. [Python reference](research/quadratic/compact.py)

Lean proves the complete frontier within the class of independent product blocks. Each block uses the original two input labels and one designated product output, with arbitrary signed inequalities on those coordinates. The final objective is fixed and rows share uniform signed fields. One of the two constructed layouts weakly dominates every admissible layout in rows, nonzeros, field widths and dense payload, including layouts that mix encodings. Each accepted source word has one completion under this interface. The proof class leaves cross-product inequalities and alternative witness coordinates open. [Product frontier](research/quadratic/ProductRows.lean) · [Composition bound](research/quadratic/ProductLayoutOptimality.lean) · [Lean and Python receipt](results/quadratic-routes-lean.json)

## Compact SAT to CSP and the hidden-variable map

SAT prefix OR gates become constant-size functional tables. The final clause is a table on at most two boundary variables; it needs no output variable. With G=sum max(width-2,0), n'=n+G, every domain is {0,1}, and c'=m+G. A gate with r distinct scope IDs has 2^(r-1) rows. A terminal binary OR has three rows on distinct variables, one row for repeated equal-sign literals, or both values for opposite literals. Unit and empty cases are explicit. Encoders calculate the unique prefix values, and decoders return original Boolean bits.

For each higher-arity source table, the hidden-variable map introduces a variable whose domain indexes its canonical distinct allowed rows. Each coordinate gets a binary compatibility table linking the original value to its indexed row value. Ordinary variables, including unused variables, stay present. An original solution determines exactly one compatible row per table; every transformed solution projects back to it. Repeated row syntax therefore never adds witnesses.

If h tables have arity greater than two, n'=n+h. Each replaced table of arity r and q rows contributes r binary tables, each with q allowed pairs; lower-arity constraints remain unchanged. Domain vectors, tuple counts, label widths and both payloads are recorded exactly. The reverse restriction inclusion changes only the relation ID.

This is established CSP encoding methodology; see [P82](PAPERS.md), definition 7 and its consistency comparisons. Tests compare support-filtered domains under restrictions in both formulations, including failures. That is a concrete transfer of propagation, with finite evidence for our implementation. No equivalence of every heuristic or every algorithm is claimed.

## CSP to functional CNF

Each explicit domain uses a one-hot vector. Exactly-one constraints use one positive clause and all pair exclusions. Complete tables impose no restriction and are skipped. Each other allowed row becomes a functional conjunction of its value bits; one clause requires some row predicate to hold. Every valid original assignment therefore has one Boolean completion, including all auxiliary conjunction values.

Let D=sum d_i, P=sum binom(d_i,2), c_active be the number of noncomplete tables, and A=sum q*max(r-1,0) on those tables. Without width-three splitting, n'=D+A, m'=n+P+3A+c_active and L'=D+2P+7A+sum q_active. A width-three target adds S variables, 3S clauses and 6S literal occurrences, where S sums max(width-3,0) over the domain positive clauses and active table clauses. Empty domains or empty tables emit the fixed false CNF with zero variables and one empty clause. The independently counted backend checks every emitted parameter.

These are polynomial maps in explicit-domain/table input length. They do not justify expanding an exponentially large succinct relation.

## Evidence and remaining work

[Family tests](tests/test_constraint_family.py) compare complete source/target witness sets, fiber sizes, decoders, inverse laws and exact parameter maps. They cover all 522 normalized small CNFs, all 256 subsets of the eight full three-variable clauses, raw repeated/signed clauses, signed PB rows, quadratic coefficient vectors and thresholds, random interacting systems, every small binary support table, higher-arity hidden variables, empty/zero-arity constraints, unused variables, label widths and malformed inputs.

[Portable fixtures](fixtures/constraints.json) include named positive, negative, nontrivial and boundary cases for every new relation. [Saved family verification](results/family_constraints.json) and mandatory primitive counting evidence are required before promotion. The broader family grid is regenerated and audited after promotion.

The four signed-row adapters also supply typed witness maps for 38 registered routes. The audit checks 209 profiles across the direct and composed maps, including 185 complete target inventories. The probes cover all three row operators, cancellation, a 128-bit sign reversal and declared widths retained by the reverse map. [Lean and Python route receipt](results/pseudo-boolean-routes-lean.json)

The local penalty equations and exact-count arguments are derived and tested here. [P83](PAPERS.md) is a relevant optimization and technique-transfer lead. Its complete construction and counting behavior remain to be audited. Open work includes stronger PB reasoning, native QUBO cut and polyhedral reasoning, alternative CSP encodings, scenario-specific Pareto comparisons, broad benchmarks and additional Lean proofs.
