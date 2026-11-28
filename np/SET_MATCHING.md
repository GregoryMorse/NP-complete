# Set packing, X3C, and three-dimensional matching

[Models and native solvers](families/set_matching.py), [direct constructions](transforms/set_matching.py), [independent exact size maps](encodings/set_matching_sizes.py), [portable cases](fixtures/set_matching.json), and [tests](tests/test_set_matching.py) cover ranks 26–29. Combined with the earlier family work, these close the implementation gap between ranks 25 and 30. See [current verification](STATUS.md) for admitted coverage and the tested snapshot.

## Precise input and witness conventions

| Relation | Input | Counted witness |
|---|---|---|
| `set-packing` | A universe of size u, t indexed sets, and signed threshold k. Equal sets and empty sets remain distinct input slots. | A full t-bit selection vector, pairwise disjoint, of size at least k. Empty rows can all be selected independently, subject to cardinality. |
| `x3c` | u divisible by 3 and a collection of **distinct** three-element sets. | A full row-selection vector covering every universe element exactly once. Its weight is necessarily u/3. This distinct-row relation is explicit; indexed exact cover remains separately available. |
| `3-dimensional-matching` | Three explicit finite parts, possibly unequal or empty; distinct triples T⊆X×Y×Z; signed k. | A subset of input triples of size at least k, with no repeated coordinate in any part. |
| `perfect-3-dimensional-matching` | Three equally sized explicit parts, each of size q; distinct triples. | A subset covering each part exactly once, hence exactly q triples. |

Coordinates have canonical IDs inside their own part. Equal numeric IDs in different parts are different elements. Triples are not ordered within a solution: a membership vector represents their selected set, so there is no q! ordering factor. Input triple order only determines bit positions. Duplicate triples are malformed. Empty perfect matching and empty X3C have one witness. Nonpositive thresholds in packing/threshold matching permit the empty selection. Part/universe sizes and the full list/incidence encoding are recorded explicitly; no exponential succinct universe expansion is claimed.

Set-family parameters include `u,t,I,s_max,n_empty,f_max`, element/set ID widths and witness width t. Packing adds k, its minimal signed bit width and `at_least` semantics. X3C adds q=u/3, uniformity 3 and distinct-row status. Matching inputs record `n_X,n_Y,n_Z,t,I=3t,k,b_k`, one ID width per part, `t*(b_X+b_Y+b_Z)` coordinate payload bits, the exact relation kind and t witness bits. The input bound can have more bits than needed after a proved local contradiction or tautology is removed.

## Direct incidence and restriction bijections

| Direction | Exact output and inverse |
|---|---|
| Independent set→packing | One universe element per graph edge; one indexed row per vertex containing its incident edge IDs. `u'=m,t'=n,I'=2m`, maximum row size is maximum degree, empty-row count is isolated-vertex count, and `f_max'=2` if m>0, else 0. k and all membership bits stay unchanged. |
| Packing→independent set | One vertex per indexed set and one edge per pair of intersecting sets: `n'=t,m'=|{{i,j}:i<j,S_i∩S_j≠∅}|`; k unchanged. Empty equal rows become separate isolated vertices. |
| Perfect 3DM→X3C | Offset the coordinate ranges. `u'=3q,t'=t,I'=3t`, with maximum row size 3 for nonempty T and no empty rows. The selected bits are identical in both directions. Distinct triples give distinct rows. |
| Perfect 3DM→threshold 3DM | Same parts and triples, threshold k'=q. A matching can have at most q triples, so feasible subsets are exactly perfect ones. |
| Threshold/perfect 3DM→packing | Offset the three coordinate ranges into a universe of size `n_X+n_Y+n_Z`; one 3-element row per triple. Keep threshold k, or q for the perfect variant, and the full membership vector. |
| X3C→packing | Same rows and universe, k'=u/3. Pairwise disjoint 3-element rows of size at least u/3 must cover the universe exactly. |
| X3C→indexed exact cover | Identical universe, rows and bits. The target admits a broader input schema, while the particular emitted instance has the same witness relation. |

Incidence construction writes its `2m` entries in O(n+m) object operations. Intersection construction accumulates pairs within incidence columns, deduplicating pairs that share several elements; its work depends on `I+Σ_e binom(f_e,2)` and sorting the emitted edges. Exact size predictors are evaluated separately, including every label-width and kind field. Scalar `(u,t,I,k)` does not determine intersection edge count; the actual intersection statistic is part of the parameter program.

## Lean proofs and a scoped incidence minimum

`SetPackingBridge.toIndependent` and `toPacking` check the identity witness maps at every signed threshold. `intersection_parameters` and `incidence_parameters` give complete space vectors. The graph-to-packing map uses edge IDs in the graph's ordered edge list. The opposite direction tests intersection between indexed positions, including duplicate and empty rows. Replaying both adapters covers 654 complete source and target profiles with 4,485 valuations in each direction. The replay checks every destination field and includes a 129-element universe and signed thresholds near the 128-bit boundary. [Proof modules](formal/NPFormal/GraphSubset/).

Fix one indexed packing row per graph vertex and require two rows to intersect exactly when the vertices are adjacent. If each element belongs to at most two rows, it can witness only one graph edge. Every edge therefore needs its own element and two incidences, so `u≥m` and `I≥2m`. The edge-incidence compiler attains both bounds. On a triangle-free graph, an element shared by three distinct rows would create a triangle. The bounds then hold without a separate frequency assumption. `two_user_minimum` and `triangle_free_minimum` prove these cases for arbitrary graph sizes.

With fixed rows and an unchanged threshold and witness codec, the zero-threshold witnesses selecting exactly two rows reveal every conflict. `fixed_rows_packing_minimum` uses this probe to derive pair faithfulness from witness correctness. In the reverse direction, `fixed_rows_intersection_edges` proves that the same probes force the graph edge count.

The registry's typed composition checker reuses S01, SM01, SM02, the subset dualities and their existing numeric and graph backends. It checks 64 exact routes on 322 profiles, covering the compiled instance, every stage factor, and the ordinary witness maps. There are 233 profiles with exhaustive target replay. [Focused verification](results/subset-destinations-focused.json). [Canonical verification](formal/verification.json).

On the triangle, one element shared by all three rows preserves all pair conflicts and gives `u=1` and `I=3`. The edge-incidence map gives `u=3` and `I=6`. This is the role of the frequency or graph-structure hypothesis in the optimum. [RR040](RESEARCH_RESULTS.md#rr040-minimum-edge-incidence-packing-on-triangle-free-graphs).

## A raw bijection from signed exact-one SAT to perfect 3DM

This locally derived construction targets ordinary distinct triples. It is not asserted to be new or globally smallest. The classic variable-cycle idea also appears in [Bosboom et al., P86](PAPERS.md); their published construction has a stronger linear-intersection promise. The compact construction here permits triples sharing two coordinates and does not claim that promise.

Let the source have n variables, m clauses of exactly three literal occurrences, and z unused variables. Occurrences, including repeated literals, have IDs i=0,…,3m−1; occurrence i belongs to clause j. Use:

- X: a clause element C_j and a leftover element c_i per occurrence.
- Y and Z: an occurrence element a_i and b_i respectively, plus a filler element y_j/z_j per clause.

For each variable, cyclically order its occurrences, writing next(i). Add two triples per occurrence. When the literal is positive, use

`M_i=(C_j,a_i,b_i)` and `N_i=(c_i,a_i,b_next(i))`.

For a negative literal, exchange C_j and c_i between these triples. Also add `F_i=(c_i,y_j,z_j)` for every occurrence i of clause j.

Each a_i occurs in M_i and N_i only, forcing exactly one. Each b_i occurs in M_i and N_prev(i) only. Its coverage equation gives `M_i=M_prev(i)`: all M choices of a variable are selected together, or all N choices. Interpret that common choice as the variable's Boolean value. A clause element C_j is covered exactly when its literal is true, so its exact coverage is the source's exactly-one condition. Exactly one leftover c_i per clause is then uncovered by the cycle choices. Its filler triple is forced, covering y_j and z_j uniquely. All other leftovers are already covered and their fillers cannot be selected.

An unused variable needs a separate two-choice component. On two elements in each part, add `(0,0,0),(1,1,1),(0,1,1),(1,0,0)` using fresh IDs. It has exactly the two perfect matchings formed by the first or last pair of triples. Choose the pair according to that original variable. Dropping unused variables would lose their factors of two.

Each source witness therefore determines exactly one full matching and conversely. The code implements both inverses. Repeated and opposite-signed occurrences keep their identities; an impossible clause such as `(x,x,x)` cannot gain a matching. The exact output is

`n_X=n_Y=n_Z=q=4m+2z`, `t=9m+4z`, `I=3t`.

All triple coordinates need `b=max(1,bit_length(q−1))` bits, giving coordinate payload `3tb` and t membership bits. Both construction and witness maps use O(n+m) object operations, with integer-ID bit costs separate. No solver or count oracle is called during construction. The zero-clause case has `2n` elements per part and `4n` triples, with exactly `2^n` matchings. The zero-variable, zero-clause case emits the single empty matching. Both signed and positive exact-one source IDs are registered.

## Direct ILP and CNF encodings

Every ILP variable represents an original set/triple bit. Let f_e be column frequencies, `g=|{e:f_e>=2}|`, `J=Σ_(f_e>=2) f_e`, and t the number of input rows.

For packing/threshold matching, singleton and unused capacity columns impose no constraint on Boolean variables. Keep only g capacity rows, and keep `−Σx<=−k` only if k>0. Thus `n'=t`, `m'=g+[k>0]`, `nnz'=J+t[k>0]`. If k>t the instance is immediately false and emits a zero-variable false ILP.

For exact variants, an unused universe element proves falsity. Otherwise emit one negative covering inequality per distinct support class and a positive capacity half only when its support size is at least two. Hence `n'=t,m'=a+g,nnz'=I_distinct+J`. A singleton equality needs only `−x<=−1`. These removals retain all original witnesses, with no projection or multiplicity.

The fixed false target has `n'=0,m'=1,nnz'=0,b_A=b_rhs=1` and one integer payload bit. Other targets use coefficient width 2 if g>0 and 1 otherwise; RHS width is the minimal signed width of the actual retained bounds. Dense payload is `n'm'b_A+m'b_rhs`. The 128-bit source-bound boundary test checks that an immediately impossible bound safely collapses to this constant target. The complete destination vectors are in [the formula ledger](REDUCTION_FORMULAS.md).

X3C and indexed Exact Cover share the same CNF encoder. A missing element gives a single empty clause on zero variables, after scanning only listed incidences. A live instance retains the original row bits and uses the direct or terminal-three form for each column. The raw forms trade helper counts against clauses, occurrences and width. Full prefix definitions give a unique extension. [Exact size formulas and policy](CLASSIC.md).

## Native transfer and counting

[Conflict-bitset search](families/independent_sets.py) is shared by graph independent sets, packing and threshold matching. Include/exclude branches preserve every feasible cardinality. A greedy clique partition bounds the remaining independent choices. Counting memoizes complete cardinality polynomials, multiplies them over disconnected conflict components, and sums coefficients above k. Free choices use binomial coefficients. These are native incidence operations; solving does not route through SAT. Balanced matching at threshold equal to the part size is recognized as perfect. A uniform r-element packing with threshold u/r is also recognized as an exact cover. These tight-bound cases reuse Algorithm X directly; thresholds above part/universe capacity are rejected locally. Small complete oracles and dense q=6 counts test the recognition without altering the raw relations.

[Algorithm X](families/exact_cover.py) is shared by indexed exact cover, X3C and perfect matching. It selects a minimum-support uncovered column, forces singleton columns and excludes conflicting rows. Iterative search avoids Python recursion limits. Residual count states retain branch multiplicity even when different prefixes reach the same residual problem; empty indexed rows contribute independent factors. Native tests count `2^100` free choices and matchings, 518,400 perfect matchings in the complete six-element-per-part instance, and a 2,000-column forced cover without recursion.

Independent matching oracles choose a subset of X and injections into Y and Z, rather than using native conflict or cover search. Independent X3C oracles choose the required u/3 rows and check their union. Both have explicit work caps; a cheap Boolean-subset oracle is retained when smaller. This makes dense small matching challenges practical while preserving complete counting.

## Evidence and remaining scope

The 11 family test methods cover 2,491 indexed packing/bound inputs, 513 graph incidence inputs, 1,354 small X3C systems with six CNF presets, 1,585 rectangular matching/bound inputs, 259 perfect matching instances, 4,488 signed exact-one formulas with 268 separate full target-subset enumerations, all 522 small CNFs through signed and positive bridges, and all 256 subsets of the eight full three-literal clauses. They also check size vectors, inverse laws, column-frequency crossovers, 128-bit source bounds, malformed schemas, part/row relabelings and large structured counts.

[32 portable cases](fixtures/set_matching.json) include empty/negative/boundary instances, equal indexed sets, missing coverage, a six-cycle packing, greedy matching traps, the complete six-element X3C system, and complete matching cases. Their counts are independently checked; no textbook prose was copied. See [hashed family evidence](results/family_sets_matching.json), [mandatory per-primitive counts](results/counting_examples.json) and [the full grid](results/family_grid.json).

These arguments and finite tests establish the implementation's current evidence, not a Lean proof of the new compiler, a global best-known reduction certificate, or competitive solver performance. The stronger P86 intersection restriction and its numerical-matching chain remain separate implementation work. General SAT reason extraction and arbitrary cross-domain heuristic transfer remain open audits.
