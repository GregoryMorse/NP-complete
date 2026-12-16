# Proof-producing SAT solver

**[Atlas SAT 0.1](native_sat/README.md)** is the current C++ experiment.
It builds the reference CLI and solver from the same **CaDiCaL 3.1.0**
objects. See the [public comparisons](native_sat/README.md#public-inputs-and-results)
and [review questions](native_sat/AUDIT.md). The Python frontend below can
also run against that reference with `--cadical np/tmp/native-sat-v1/cadical.exe`.

## Python frontend and historical measurements

The Python DIMACS frontend runs CaDiCaL for decision SAT. It checks every SAT model against the original formula. With `--proof`, it writes text DRAT on UNSAT. Use DRAT-trim to check that proof against the original DIMACS. CaDiCaL 3.0.0 is the tested native backend. [CaDiCaL 3.0.0](https://github.com/arminbiere/cadical/tree/rel-3.0.0) · [DRAT-trim](https://github.com/marijnheule/drat-trim)

```powershell
python -B -m np.competitive_sat instance.cnf --cadical cadical --arithmetic --proof answer.drat --timeout 30
drat-trim instance.cnf answer.drat
```

`--arithmetic` enables local circuit analysis, `--gaussian` enables bounded sparse parity elimination, and `--lookahead 1` or `--lookahead 2` enables probing. `--matching` learns from assignment constraints and `--matching-paths` also recovers mutexes through binary implication paths. These passes can be combined. `--extended-preprocessing` enables blocked, covered and globally blocked clause elimination in CaDiCaL. The decision solver uses exit codes 10, 20 and 0 for SAT, UNSAT and UNKNOWN. The timeout accounts for elapsed preparation time before starting the native process.

## Technique coverage

The IDs below refer to the [91-entry inventory](SAT_TECHNIQUES.md). Native passes run according to CaDiCaL's internal schedules and budgets. The extended profile changes three native defaults. [CaDiCaL option definitions](https://github.com/arminbiere/cadical/blob/rel-3.0.0/src/options.hpp) · [CaDiCaL implementation paper](https://cca.informatik.uni-freiburg.de/papers/BiereFallerFazekasFleuryFroleyksPollitt-CAV24.pdf)

| Where | Techniques |
| --- | --- |
| Native CDCL | Reason trail, first-UIP, backjumping, recursive minimization, conflict-driven branching, phase saving, restarts, database reduction, watched and blocking literals, scheduled inprocessing (054–064). |
| Native simplification | Unit propagation, subsumption and strengthening, probing, vivification, SCC-based literal substitution and contradiction detection, transitive reduction, bounded and gate-aware elimination, bounded variable addition, SAT sweeping (004–008, 016–018, 020, 023–024, 026, 049). |
| Extended profile | Blocked and covered clause elimination (028, 030), plus globally blocked clause elimination. |
| Repo arithmetic passes | RUP additions, small XOR extraction, bounded sparse Gaussian elimination, gate recognition and proof logging (031, 044–046, 090). |
| Repo look-ahead pass | Failed literals, necessary assignments from both branches, bounded double look-ahead, local clause learning and binary implications derived by probing (008–011, 014). |
| Repo matching pass | Assignment recognition, all-different filtering and Hall explanations at preprocessing time (031, 091). |
| Other repo interfaces | Component decomposition, cached counting DPLL, declared free-variable accounting and functional circuit definitions (043, 074–077, 082). The [structural DPLL prototype](STRUCTURAL_SAT.md) learns explained graph cuts (091). |

Gaps include the dedicated look-ahead branching scores and implication trees, the general and specialized autarky algorithms, unbounded-width parity reasoning, exact counting by knowledge compilation, and live cross-domain inference inside CDCL. CaDiCaL supplies incremental solving and failed-assumption queries through its native API. The DIMACS frontend currently exposes single calls. [IPASIR-UP](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SAT.2023.8)

The optional [component counter](component_counting.py) decomposes the residual formula after propagation. It multiplies the component counts and accounts for declared variables outside all residual clauses. Each cached subproblem includes its residual clauses and its remaining variables. Use `np.component_counting.count_component_models` to select it.

## Circuit reasoning from ordinary CNF

The [arithmetic pass](preprocessing/arithmetic.py) infers short parity equations from complete local clause sets. Two equations sharing all but one port give an equality or disequality between the remaining ports. The pass also recognizes the repo's compact ten-clause full adder, and full adders with a majority carry and a flat or chained XOR sum. It confirms the local truth table before using the relation `a + b + c = sum + 2 × carry`. When both outputs are zero, all three inputs must be zero. When both outputs are one, all three inputs must be one. This yields six short clauses that the Boolean solver can propagate directly.

Every learned clause has a local resolution derivation serialized as RUP additions. The proof prefix deletes intermediate nonunit clauses before the native trace begins, so only the consequences and any derived units enter CDCL. The prefix and the native trace can be checked as one proof on the original instance. The arithmetic additions preserve the full model set, including auxiliary variables. CaDiCaL's decision-only elimination and witness reconstruction are separate operations.

Gaussian elimination uses the extracted XOR rows and input units to build a sparse echelon basis over GF(2). A row sum is certified by resolving away the shared variables. An accepted sum can take part in later eliminations. To bound certificate work, the pass limits projected rows to four variables and each pair of source rows to six variables in total. [Proof generation for CDCL solvers using Gauss–Jordan elimination](https://arxiv.org/abs/2304.04292)

Look-ahead takes place after arithmetic preprocessing. It emits conditional clauses and resolves the two polarities to obtain shared assignments. Depth two probes one variable in the affected residual clauses. A secondary conflict produces a binary reason guarded by the primary assumption. Both depth and propagation work are bounded. The learned clauses have a RUP proof that follows the arithmetic proof prefix. [Handbook of Satisfiability chapter on look-ahead](https://www.cs.cmu.edu/~mheule/publications/p01c05-lah.pdf)

Column-wise multiplier verification suggests testing whether several adjacent recovered adders give useful consequences about entire carry columns. That is a larger unit of reasoning than the currently implemented individual-cell checks. [Incremental column-wise verification of arithmetic circuits](https://doi.org/10.1007/s10703-018-00329-2)

## Matching deductions from assignment constraints

The [matching pass](preprocessing/matching.py) recovers disjoint exactly-one rows from ordinary CNF and groups their choices into columns of pairwise conflicts. The optional path search recovers conflicts transmitted through binary implications, including functional prefix counters. Choice literals may be signed and renamed. The pass selects one partition of the recognized choices, which can leave some overlapping constraints undetected.

The matching kernel comes from the graph-map solver. An alternating graph, reachability from free columns, and strongly connected components determine which choices occur in a matching covering every row. A choice outside all such matchings yields a conditional Hall deficiency. The proof generator blocks the injective prefixes of the deficient row set with reverse-unit-propagation clauses. It keeps the learned units in the search formula and deletes temporary nonunit proof clauses before the native trace. These additions preserve the full model set. The default proof budget is 4,096 prefix steps with at most eight rows per Hall certificate. Detections above those limits are counted separately and left to CDCL. [Régin’s matching filter](https://cdn.aaai.org/AAAI/1994/AAAI94-055.pdf)

```powershell
python -B -m np.tools.benchmark_matching --holes 6 --cadical cadical --checker drat-trim
python -B -m np.tools.benchmark_matching --holes 6 --sequential --cadical cadical --checker drat-trim
```

| Six-slot pigeonhole encoding | Baseline conflicts | Conflicts with matching | Matching proof additions |
| --- | ---: | ---: | ---: |
| Pairwise mutexes | 203 | 0 | 1,957 |
| Functional prefix counters | 179 | 0 | 1,957 |

DRAT-trim verified both original-CNF proofs in each comparison. The counter encoding recovered 218 mutexes through implications. On the satisfiable extra-slot variant, the pass excluded all six unsupported choices of the final row in both encodings. CaDiCaL already found a model with zero conflicts on that variant. The matching-generated pigeonhole proofs were 84,124 bytes each, compared with 16,265 and 10,209 bytes for the native baseline proofs.

## Reproduce the multiplier comparison

```powershell
python -B -m np.tools.benchmark_cdcl_arithmetic --cadical cadical --checker drat-trim --factors 19 23 --timeout 25
python -B -m np.tools.benchmark_cdcl_arithmetic --cadical cadical --checker drat-trim --factors 43 59 --timeout 25 --extended-preprocessing
python -B -m np.tools.benchmark_cdcl_arithmetic --cadical cadical --checker drat-trim --factors 211 239 --timeout 40
```

Each command compares the same backend with arithmetic off and on, using two independent encodings of the same factorization instance and an equivalence test of the schoolbook and Karatsuba products. It independently multiplies factors from SAT models, checks UNSAT proofs against the original CNFs, and reports runtime, clause counts and proof size as JSON. Use `--factors` to choose the input generator's factors. The CNF pins the product and operand widths.

On Windows with CaDiCaL 3.0.0, all three products factored correctly in both encodings. DRAT-trim verified all six equivalence proofs. These are single-run solve times including process startup. Each pair uses the same native preprocessing profile.

| Operand bits | Adders detected in equivalence CNF | Baseline solve | Arithmetic solve | Proof size with arithmetic |
| --- | ---: | ---: | ---: | ---: |
| 5 | 110 | 0.103 s | 0.255 s | 285,188 bytes, down from 295,978 |
| 6 | 142 | 0.239 s | 0.336 s | 1,232,788 bytes, up from 1,128,749 |
| 8 | 284 | 17.200 s | 20.161 s | 27,168,508 bytes, down from 27,191,196 |

The arithmetic pass increased solve time on these equivalence cases, so it is opt-in. Competition-scale performance and reasoning across multiple carry columns remain unmeasured. The [benchmark plan](SOLVER_TARGETS.md) describes the public and held-out workloads.

## Factorization across operand widths

[The factorization encoder](encodings/factorization.py) takes the product and both operand widths and returns the CNF and the original operand wires. Compared with summing partial rows one at a time, carry-save multiplication compresses each weight column to two bits and uses one final carry-propagating addition.

The optional low-residue constraints add no variables. For a fixed low word `a`, set `d = gcd(a, 2**r)`. If `d` divides the target, the low product determines the other operand modulo `2**r / d` by modular inversion. Otherwise that choice of `a` is impossible. The clauses encode either case and are consequences of the exact product. For odd products and `r >= 1` they add `2 + (r - 1) * 2**(r - 1)` clauses, including two oddness units.

```powershell
python -B -m np.tools.benchmark_cdcl_arithmetic --cadical cadical --factor-only --factors 40009 50021 --encoding schoolbook --encoding carry-save --variant baseline --residue-bits 6 --timeout 15
python -B -m np.tools.benchmark_cdcl_arithmetic --cadical cadical --factor-only --factors 755257 778397 --encoding carry-save --variant baseline --variant gaussian --variant double-lookahead --residue-bits 6 --timeout 4
```

`--factor-only` times model search and checks each returned product by integer multiplication. Repeated `--encoding` or `--variant` flags select the comparisons. The 16-bit-per-operand fixed case used 5,827 schoolbook clauses and 3,217 carry-save clauses. The following are single-run carry-save timings. Only the final three rows use the four-second limit.

| Factors | Bits per operand | Baseline | Six low-residue bits |
| --- | ---: | ---: | ---: |
| 2,917 × 3,889 | 12 | 0.049 s | 0.072 s |
| 40,009 × 50,021 | 16 | 0.274 s | 0.135 s |
| 786,433 × 999,983 | 20 | 0.046 s | 0.027 s |
| 755,257 × 778,397 | 20 | 1.862 s | Timeout |
| 4,160,371 × 3,272,069 | 22 | Timeout | Timeout |
| 15,202,813 × 13,997,201 | 24 | Timeout | Timeout |

The residue clauses helped some instances and slowed others. The seeded ladder uses Python's `Random(5839)` to draw odd candidates in each exact-width interval, accepting primes by trial division. Both seeded cases above 20 bits per operand remain unsolved within the measured budget.

## Deductions shared across multiplier encodings

The exact [NTT encoder](encodings/ntt.py) retains the raw convolution coefficients as Boolean words. For nonempty operands it pads to the next power of two at least as large as the number of coefficients. The chosen prime field has a root of that order and a modulus greater than the maximum raw coefficient. Pointwise multiplication followed by the inverse transform therefore recovers the integer coefficients exactly. An ordinary carry pass reconstructs the product. The experimental encoder supports transforms of up to 64 points.

At a low-bit cut of width $k$, write the operands as $a=x+Ru$ and $b=y+Rv$, where $R=2^k$. A candidate pair of low words fixes $Q=(N-xy)/R$ and leaves the suffix equation $Ruv+yu+xv=Q$. For odd $N$ and $k>0$ there are exactly $2^{k-1}$ modular pairs before any width or interval check. The [cut analysis](factorization_frontier.py) brackets the product for each such pair and derives unit clauses for bits shared by all survivors. Pass `frontier_bits=k` to `factorization_cnf` to add those clauses.

The benchmark compares baseline search, explicit oddness of both operands, and the full set of inferred units. To certify the units, it adds a clause requiring at least one of them to be false to the baseline CNF and checks the resulting UNSAT proof with DRAT-trim. The solver receives the product and operand widths. Each SAT result is also checked by integer multiplication.

```powershell
python -B -m np.tools.benchmark_factorization_frontier --factors 11 19 --cut 3 --cadical cadical --checker drat-trim --timeout 16
python -B -m np.tools.benchmark_factorization_frontier --factors 40009 50021 --cut 8
```

At cut three, $N=209$ and $N=187$ each have four modular pairs and two interval survivors. These survivors force both operands odd and the bit of weight four to be zero in both operands. DRAT-trim verified these units in carry-save, Karatsuba, and NTT for both products. It also verified the oddness-only deductions the cut found for $N=391$ in all three encodings.

| Product | NTT baseline conflicts | With oddness | With all cut deductions |
| --- | ---: | ---: | ---: |
| 209 | 18,176 | 7,753 | 3,618 |
| 187 | 17,598 | 8,537 | 4,489 |
| 391 | 57,529 | 34,391 | 34,391 |

For the 4×5-bit fixtures, carry-save uses 236 clauses, Karatsuba uses 1,148, and NTT uses 33,414. Carry-save needed zero conflicts in these runs. The transferable deductions reduced NTT search, while carry-save remained cheaper on these fixtures.

### What a cut can merge

The bounded reference oracle scans the smaller suffix interval of each surviving state and computes the exact set of ordered suffix pairs. The inexpensive clause generator uses only modular and interval reasoning. Counts are reported as unknown when the oracle trial budget is exceeded.

| Test factors | Cut width | Interval survivors | Classes under operand swap | Quotient buckets | Exact oracle trials |
| --- | ---: | ---: | ---: | ---: | ---: |
| 211 × 239 | 4 | 8 | 4 | 3 | 64 |
| 2,917 × 3,889 | 6 | 32 | 16 | 14 | 1,024 |
| 40,009 × 50,021 | 8 | 128 | 64 | 48 | 16,384 |
| 755,257 × 778,397 | 10 | 512 | 256 | 197 | 262,144, over the default budget |

A quotient bucket can combine states with unequal completion sets. For $N=1353$ with two six-bit operands and $R=16$, the states $(x,y)=(1,9)$ and $(3,3)$ both survive the interval check and have $Q=84$. The first allows $(u,v)=(2,2)$ and the second has no completion. This collision remains after accounting for operand swap. A polynomial bound on a computable representation of exact residual states is still open.

### Carry propagation and wider factorization tests

The [carry propagation pass](factorization_carries.py) bounds each raw product coefficient using fixed zero and one bits in both partial operands. It computes these bounds with shifted integer masks and population counts. Starting with carry zero, it propagates the attainable integer interval of carries across the output digits. If the incoming carry lies in $[L,H]$ and the coefficient lies in $[l,h]$, the next carry lies in $[\lceil(L+l-n_j)/2\rceil,\lfloor(H+h-n_j)/2\rfloor]$. The interval is exact for the relaxation in which different columns choose their coefficients independently.

`--carry-filter` checks each survivor at the selected low-bit cut. `--carry-probes` tests both values of a bounded number of operand bits and compares the deductions with endpoint product bounds under the same probe budget. Both options can contribute unit clauses to the native encoding comparison. The corresponding Python keywords are `carry_filter` and `carry_probes` on `factorization_cnf`.

- For $N=1353$, the carry check cuts the interval survivors from three to two by removing $(3,3)$. It fixes the bit of weight two to zero in both factors.
- For $N=209$, the carry check cuts the interval survivors from two to one. Together with root probing and the leading bits, the resulting units fix both operands. DRAT-trim verified the units against carry-save, Karatsuba, and NTT. NTT search went from 18,176 baseline conflicts and 7,753 with explicit oddness to zero with the combined deductions.
- For $N=13613020977599$, a seeded 44-bit product of two 22-bit primes, the baseline and oddness-only carry-save profiles timed out at 15 seconds. The augmented profile returned checked factors in 6.28 seconds. Product bounds alone derive the two extra leading-bit units used in that run. DRAT-trim verified the implication.

```powershell
python -B -m np.tools.benchmark_factorization_frontier --factors 11 19 --cut 3 --carry-filter --carry-probes 32 --cadical cadical --checker drat-trim --timeout 15
python -B -m np.tools.benchmark_factorization_frontier --factors 4160371 3272069 --cut 8 --carry-filter --carry-probes 32 --encoding carry-save --max-oracle-trials 0 --cadical cadical --checker drat-trim --timeout 15
```

RSA-280 is the open 928-bit entry on the challenge list as of November 28, 2026. The wide experiments use reproducible synthetic prime pairs, certified during generation by trial division and Pocklington's criterion. These runs measure preprocessing with the exhaustive suffix oracle disabled. [RSA Factoring Challenge status](https://en.wikipedia.org/wiki/RSA_Factoring_Challenge)

| Product bits | Seed | Carry survivors at cut eight | Carry filter time | Bits from product bounds | Additional carry-probe bits |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 928 | 5839 | 128 of 128 | 0.050 s | 2 | 0 |
| 928 | 31807 | 128 of 128 | 0.051 s | 0 | 0 |
| 1024 | 5839 | 128 of 128 | 0.057 s | 4 | 0 |
| 1023 | 31807 | 128 of 128 | 0.057 s | 4 | 0 |

```powershell
python -B -m np.tools.benchmark_factorization_frontier --synthetic-width 512 --seed 5839 --cut 8 --carry-filter --carry-probes 32 --max-oracle-trials 0
```

### Correlations across product columns

The [window pass](factorization_windows.py) keeps a single value for each operand bit used across a short run of columns. For a window of $w$ columns, the weighted sum of its raw coefficients and the incoming carry must equal the window's output digits plus $2^w$ times the outgoing carry. A bounded enumeration of the shared bits yields portable units and binary clauses. For the benchmark's `additional_clauses`, each clause's negation was still feasible in the independent-column relaxation under the same operand domains.

For $N=209$, four-column windows produced 19 clauses, including seven beyond independent columns. Adding them to the previous cut units brought NTT from 3,618 conflicts to zero. DRAT-trim verified the combined deductions for all three encodings. On the seeded 44- and 48-bit carry-save cases, the combined window profile timed out at 16 seconds and both implication proofs verified. The 44-bit profile with just the cut and leading-bit units solved in 6.28 seconds in the earlier comparison. The 48-bit fixture also timed out with baseline, oddness-only, and cut and leading-bit units at 16 seconds.

The path scan uses a different exact projection. Two adjacent convolution columns form an alternating path of operand bits, with a weight of one or two for each product term. A dynamic program tracks the last bit and the set of reachable weighted totals. It intersects those totals with the carry ranges at both ends and can inspect every adjacent pair, including the middle of a wide product. Each pair has its own witness for membership in the projection. An efficient way to enforce global compatibility of these witnesses remains open. For two three-bit operands and product 46, independent columns have a feasible carry sequence, and the path scan rejects it at the second pair.

`--only-stricter-windows` retains the clauses that survive the independent-column ablation. With this setting the seeded 44-bit case gains two binary clauses, which together force exactly one of the operand bits of weight four to be set. In a separate check the selected profile found verified factors in 2.25 seconds and 62,875 conflicts. The leading-bit profile previously used 6.28 seconds and 111,257 conflicts. The selected 48-bit profile timed out at 16 seconds.

| Product bits | Seed | Additional four-column clauses | Adjacent pairs checked | Pairs with fewer allowed totals | Path scan time |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 928 | 5839 | 2 | 926 | 460 | 0.069 s |
| 928 | 31807 | 2 | 926 | 461 | 0.069 s |
| 1024 | 5839 | 2 | 1022 | 510 | 0.090 s |
| 1023 | 31807 | 2 | 1022 | 508 | 0.091 s |

```powershell
python -B -m np.tools.benchmark_factorization_frontier --factors 11 19 --cut 3 --window-columns 4 --cadical cadical --checker drat-trim --timeout 16
python -B -m np.tools.benchmark_factorization_frontier --factors 4160371 3272069 --cut 8 --carry-filter --carry-probes 32 --window-columns 4 --only-stricter-windows --encoding carry-save --max-oracle-trials 0 --cadical cadical --checker drat-trim --timeout 16
python -B -m np.tools.benchmark_factorization_frontier --synthetic-width 512 --seed 5839 --cut 8 --window-columns 4 --column-pair-scan --max-oracle-trials 0
```

### Exact windows and guarded carry joins

`window_totals` in [factorization_windows.py](factorization_windows.py) computes the exact set of weighted raw totals for up to eight consecutive columns. It visits one operand's bits in ascending order and introduces the other operand's bits in descending order. For a window starting at column $s$ with width $w$, the contribution of bit $a_i$ is $a_i\sum_{j=0}^{w-1}2^j b_{s+j-i}$. The dynamic program retains the last $w-1$ introduced bits and a bitset of reachable totals for each state. The state count is exponential in the window width. The total range and the sweep length grow with the operand widths.

The [carry join pass](factorization_joins.py) projects each of two adjacent windows onto the carry they share. The projection uses exact local totals together with interval bounds on the outer carries. It intersects the projections while holding a small number of shared operand bits to the same values. If the intersection is empty, those bit assignments imply a blocking clause. The windows can still have differing witnesses for other shared bits. The benchmark reports how many blockers required the intersection to empty while both individual projections still had support.

The pass is opt-in through `factorization_cnf(..., join_columns=4)`. `join_assumptions` accepts a tuple of signed original operand literals. Each learned clause includes the negation of the assumptions that were used to derive it. Defaults cap the search at eight boundaries, two shared bits per boundary, and 128 window projections. The benchmark can raise these caps with `--join-budget BOUNDARIES ANCHORS PROJECTIONS`.

| Product and operand widths | Join clauses | Joint blockers | NTT conflicts with just oddness | NTT conflicts with joins |
| --- | ---: | ---: | ---: | ---: |
| 65, 3 × 4 | 5 | 1 | 3,061 | 0 |
| 273, 4 × 5 | 7 | 4 | 12,881 | 0 |

DRAT-trim verified the implications in carry-save, Karatsuba, and NTT, including the recursive Karatsuba case for 273. Carry-save and Karatsuba encountered zero conflicts on both fixtures before adding the clauses. With product 35 and three-bit operands, assuming literal `2` produced the guarded clause `(-2, -5)`. All three encodings verified it and both factor orders survived exhaustive checking.

The paired carry-save runs used the cut-eight carry filter, 32 operand probes, and the four-column clauses that survived the independent-column ablation. The second profile appended the new clauses from both the root join and the join under `(2, -3)`. Each pass used a budget of 16 boundaries, three shared bits and 320 projections. DRAT-trim verified the appended clauses against the original multiplier CNF for both products.

| Semiprime | New clauses | Existing profile | With joins |
| --- | ---: | ---: | ---: |
| 13,613,020,977,599 (44 bits) | 5 | 3.08 s, 62,875 conflicts | 16 s timeout |
| 212,796,829,326,413 (48 bits) | 7 | 16 s timeout | 8.29 s, 145,023 conflicts |

The benchmark checks each returned factorization by multiplying the decoded operands. `--join-with-root` includes the root clauses alongside the guarded pass. The joined profile helped on the 48-bit fixture and regressed on the 44-bit fixture.

For the seed-5839 synthetic 1,024-bit product, the four-column window at offset 510 reduced 7,656 independently reachable totals to 7,637 exact totals in about 5 ms. With a budget of 16 boundaries, three shared bits and 320 projections, the join scan took about half a second and found zero blockers or carry eliminations, both at the root and with assumptions `(2, -3)`. This measures local preprocessing. Global compatibility across the full product remains unresolved.

```powershell
python -B -m np.tools.benchmark_factorization_frontier --factors 5 13 --cut 0 --join-columns 4 --cadical cadical --checker drat-trim --timeout 16
python -B -m np.tools.benchmark_factorization_frontier --factors 13 21 --cut 0 --join-columns 4 --cadical cadical --checker drat-trim --timeout 16
python -B -m np.tools.benchmark_factorization_frontier --factors 5 7 --cut 0 --join-columns 4 --join-assume 2 --cadical cadical --checker drat-trim --timeout 16
python -B -m np.tools.benchmark_factorization_frontier --factors 13997201 15202813 --cut 8 --carry-filter --carry-probes 32 --window-columns 4 --only-stricter-windows --join-columns 4 --join-budget 16 3 320 --join-with-root --join-assume 2 --join-assume=-3 --encoding carry-save --max-oracle-trials 0 --cadical cadical --checker drat-trim --timeout 16
python -B -m np.tools.benchmark_factorization_frontier --synthetic-width 512 --seed 5839 --cut 8 --max-oracle-trials 0 --join-columns 4 --join-budget 16 3 320
```

### Fixed-dividend division

`factorization_cnf(..., encoding="division")` keeps the original ordered factor wires and processes quotient digits from most significant to least significant. For a $b$-bit quotient, set $R_b=\lfloor N/2^b\rfloor$ and impose $R_i=2R_{i+1}+N_i-pq_i$ for each digit $i$. The circuit checks the high bit against the final borrow so each remainder fits in the divisor width. It implements $R_0=0$ with wire equalities. For a valid product, $R_i=\lfloor p(q\bmod 2^i)/2^i\rfloor$, so the width bound keeps every valid pair. Conversely, unrolling to $R_0=0$ gives $N=pq$. The functional gates give each ordered pair a unique extension. The emitter uses $O(ab)$ gates for an $a$-bit divisor and a $b$-bit quotient. A published comparison proposes using a division circuit for factoring. [Factoring semi-primes with (quantum) SAT-solvers](https://pmc.ncbi.nlm.nih.gov/articles/PMC9107490/)

The tests count the full CNF models for all 196 targets with operand widths one to three. They also check signed input wires, zero operands, and composition with optional arithmetic clauses. The native benchmark checks returned factors by integer multiplication. The hints here are the cut-eight carry filter, 32 operand probes, and the four-column clauses retained by the independent-column ablation.

| Product bits | Carry-save | Carry-save with hints | Division | Division with hints | Pollard rho |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 44 | 12 s timeout | 4.43 s | 4.52 s | 12 s timeout | 1.4 ms |
| 48 | 12 s timeout | 12 s timeout | 12 s timeout | 12 s timeout | 1.0 ms |
| 52 | 6 s timeout | 6 s timeout | 6 s timeout | 6 s timeout | 6.6 ms |
| 56 | 6 s timeout | 6 s timeout | 6 s timeout | 6 s timeout | 12.6 ms |

The 44- and 48-bit cases reuse the fixtures above. The 52- and 56-bit cases use synthetic operand widths 26 and 28 with seed 5839. The arithmetic comparison used Python Pollard rho with Floyd cycle detection, $x\mapsto x^2+c\bmod N$, initial state two, $c=1,\ldots,8$, and at most 20,000 iterations per start. It checked each divisor by division.

For the 48-bit fixture, fixing the low byte of the first factor to 145 produced checked factors in both encodings. Fixing it to 147 produced DRAT-checked UNSAT proofs. Carry-save needed 38,565 conflicts and 1.48 s to reject that branch. Division needed 22,130 conflicts and 0.82 s. Those timings measure the solve, and the checker ran separately.

```powershell
python -B -m np.tools.benchmark_factorization_frontier --factors 4160371 3272069 --cut 8 --carry-filter --carry-probes 32 --window-columns 4 --only-stricter-windows --encoding carry-save --encoding division --max-oracle-trials 0 --cadical cadical --checker drat-trim --timeout 12
```
