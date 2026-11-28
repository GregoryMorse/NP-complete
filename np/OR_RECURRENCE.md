# An all-arity recurrence for isolated OR clauses

Research date: 2026-10-29. [Implementation](research/or_family.py), [isolation certificates](research/isolation.py), [independent forest counter](testing/forest_cnf.py), [tests](tests/test_or_recurrence.py), [size/frontier data](research/or_family_cases.json). This extends the even-only construction to every positive arity, without a search at each new k. It recodes an isolated witness space; it does not retain shared source-variable ports.

## The missing successor step

Suppose F has m models on N variables. Let P be R signed pins whose conjunction selects exactly one model t of F. Introduce a free bit b and selector s, retain every row of F, and add

```
(-s OR p) for each p in P
(-s OR -b).
```

With s=false there are 2m models: any F model and either b. With s=true, the pins force t and b=false, yielding one model. The result has 2m+1 models, N+2 variables, M+R+1 clauses and L+2R+2 occurrences. Its width is at most max(old_width,2). The new singleton branch is itself isolated by the single pin s=true.

This is a witness construction, not just a count equation. Source rank zero goes to the singleton branch; each positive rank splits by divmod two into a child rank and b. The inverse reads s and recombines the rank. The actual emitted selector rows, semantics, width/size formulas and full ordinary-model bijection are checked in [ModelSuccessor.lean](formal/NPFormal/ModelSuccessor.lean). Python certificates supply complete unit-propagation reason traces selecting t; those traces are replayed without solving or enumerating models. The Python certificate checker is tested, not formally refined.

## A uniform binary recurrence

Write the state as (N_k,M_k,R_k), where R_k is a constructive isolating-pin count. Start at OR1 with the true zero-variable formula and (0,0,0). For a>=1:

| Source arity | N | M | R |
|---|---|---|---|
| 2a | N_a+a+1 | M_a+a | R_a+1 |
| 2a+1 | N_a+a+3 | M_a+a+R_a+2 | 1 |

The even step takes the disjoint product of F_a and the binary star `(c OR x_i)`, i=1,...,a. The star has 2^a+1 models and is isolated by c=false. Thus its product count is `(2^a-1)(2^a+1)=2^(2a)-1`. The odd step applies the successor construction to that even formula: `2*(2^(2a)-1)+1=2^(2a+1)-1`.

For this canonical construction, all rows are binary and its primal graph is a forest. Each star adds a tree component with one pin. The successor selector joins one pinned vertex from each old tree component plus the new free leaf. It produces a tree and resets R to one. Hence

```
M_k = N_k-R_k
L_k = 2M_k
N_k = k + floor(log2(k)) + popcount(k) - 2        (k>=1).
```

If k is a power of two, R_k=log2(k); otherwise R_k=the number of trailing zero bits of k plus one. For k>=2, M_k<=N_k-1. In particular `N_k<=k+2floor(log2(k))-1` and the literal count is at most `2k+4floor(log2(k))-4`. This gives near-linear output sizes and logarithmic recursion depth for **every** arity. OR0 remains the separately handled empty, unsatisfiable clause.

[ORRecurrence.lean](formal/NPFormal/ORRecurrence.lean) proves the recurrence costs, exact variable identity, M=N-R, bounds, natural-number binary-digit coverage and the power interval defining floor-logarithmic depth. These are unrestricted theorems, not extrapolations from tested sizes. The complete recursive CNF assembly and Python rank/certificate frontend are still implementation-refinement obligations; the generic typed successor constructor and its witnesses are closed.

At k=8192, the canonical construction has (N,M,L)=(8204,8191,16382), versus the full-iff prefix's (16381,24568,57326). Both are exact on their stated interfaces. Source/target counts are 2^8192-1; testing uses an independent sum-product forest algorithm and big integers, not a list of those models. No SAT-solver speed claim follows from smaller formulas.

## Preserve useful small bases and construction interfaces

The practical portfolio additionally uses the smaller OR3/OR4/OR5/OR6 bases and both plus-formula constructions. `or_codecs(k)` exposes the terminal N/M/L/width frontier; `_or_states(k)` retains a separate N/M/L/width/R frontier for future steps. Equal state vectors share a representative. This is a recurrence-family frontier, not all possible bounded-width formulas.

The extra R coordinate matters. Combining the six-variable OR5 target with the two plus-count formulas at a=5 gives two exact OR10 states:

| State | N | M | L | Width | R | Successor OR11 (N,M,L) |
|---|---|---|---|---|---|---|
| Two-edge plus | 12 | 8 | 19 | 3 | 4 | (14,13,29) |
| Star plus | 12 | 9 | 19 | 3 | 3 | (14,13,27) |

The first dominates as an ordinary terminal instance. The second yields two fewer occurrences at the next step. Discarding it from the construction-state library loses that improvement. The generic successor cost explicitly depends on R, so state-aware dominance preserves validity under both constructors. This is a concrete application of the established principle that dynamic-programming states must retain future-relevant information, not a new general dominance principle.

Exact size maps for the guarded whole-formula compiler continue to sum each selected local vector as documented in [OR_FAMILY.md](OR_FAMILY.md). No primitive registry or family-square admission changes here. An unused bit supplies a dominated factor-two comparator with N+1 and unchanged M/L; tiny tests check its two completions per original witness. Decision-only handling can drop a known satisfiable isolated block, so the count-preserving bounds do not apply to that contract.

## Evidence, limits and prior work

Tests exhaust tiny successor source/target model spaces, both inverses and strict tags. An independent binary-forest sum-product oracle is checked against every raw zero/one/two-row formula on up to three variables, then counts recurrence instances through arity 8192. Large boundary ranks, odd arities, free bits, invalid pins, forged reasons, contradictions and cycle rejection are included. The formal fixture checks all binary cost words through depth eight, 142 isolated-corner profiles with 2104 raw valuations, and all 60 assignments of four actual emitted CNFs.

This is an all-arity constructive upper bound. It does not prove optimum N/M/L for every k; OR8 still has a ten-variable construction against a nine-variable lower bound. Smaller concrete bases improve later costs but do not alter the universal canonical theorem.

Prescribed-count representative formulas already occur in P98, Chakraborty et al., [From Weighted to Unweighted Model Counting](https://www.ijcai.org/Proceedings/15/Papers/103.pdf), Section 4, Lemmas 1-2. Their chain-formula CNF clauses need not have bounded width. P95, [CNFs and DNFs with Exactly k Solutions](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SAT.2025.9), minimizes clause/term counts without our fixed-width interface. Those are relevant prior art, not prior-art exclusions for this particular recurrence. Novelty of the specific bounded-width construction and its exact size/state analysis is unestablished; see RR013-RR014 in [the ledger](RESEARCH_RESULTS.md). No external implementation was copied.
