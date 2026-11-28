# Direct reduction atlas and exact accounting

Snapshot: 2026-10-27. **24 R-series construction records**, with R02 containing two alternatives. R01–R03 are implemented and tested. R04–R24 retain their original specification/review status. H-series constructions in [HAMILTONIAN.md](HAMILTONIAN.md) and [K4.md](K4.md), [Rubin's RB01 maps](RUBIN_AUDIT.md), and [T01 arithmetic circuits](TSP_SAT.md) now cover K=5 under the reviewed-composition policy. The [parameter ledger](REDUCTION_FORMULAS.md) covers 33 primitives (21 bijective, 12 decision-only), with [machine-readable expressions](reduction_formulas.json), constants, widths, bits and fiber laws. [Seven explicit routes](COMPOSITION.md), including five fallbacks, retain composed formulas/review status. No record claims literature optimality. Source families appear in [PAPERS.md](PAPERS.md).

## Semantics and metrics

`A → B` means a deterministic polynomial-time many-one reduction of decision instances. `#A(x)` counts witnesses of the particular relation, not an intrinsic property of a language. **Bijective** means an explicit efficient forward/backward witness map; **parsimonious** alone means equal counts; **factor** means a stated multiplicity; **decision-only** promises only existence equivalence. Turing/interpolation/weighted reductions live in a separate queue.

CNF metrics: n declared variables, m raw clauses, L raw literal occurrences, wᵢ clause widths. Graph metrics: v vertices, e undirected edges, a directed arcs. Set systems: U universe size, t indexed sets, I incidences. Integer problems also record bit lengths. Duplicated clauses/literals are counted before normalization; duplicate sets/items remain indexed.

Time below is a word-RAM construction bound with identifiers in machine words. Emitting identifiers in binary multiplies appropriate output terms by O(log(output size)); large-integer arithmetic has its own bit cost. No wall-clock runtime follows from an output-size formula. Equality of decision answers alone does not imply witness-decoder surjectivity; R02D happens to have that stronger projection property.

## Implemented first square

### R01. Identity A → A

Same instance and witness. Output size unchanged; zero auxiliary objects. A shared immutable view costs O(1), serialization costs its output length. Implemented for `sat` and `3sat`. **Bijective.**

### R02. CNF-SAT → width-at-most-three SAT

Let `S = Σᵢ max(wᵢ−3, 0)`. Leave short clauses, including empty ones, unchanged. For a long clause `(l₁∨…∨l_w)`, introduce `w−3` prefix variables. Starting with `p=l₁`, for each literal `l₂,…,l_(w−2)` create fresh z, emit `(p∨l∨¬z)`, and set p=z; finish with `(p∨l_(w−1)∨l_w)`.

**R02D, decision chain:** emit only those clauses. `(n',m',L')=(n+S,m+S,L+2S)`. Every satisfying original assignment has an extension, and every target assignment projects to a satisfying original one. Extensions need not be unique.

**R02P, prefix equivalences:** also emit `(¬p∨z)` and `(¬l∨z)` at each gate, imposing `z ↔ (p∨l)`. Then `(n',m',L')=(n+S,m+3S,L+6S)`. Each input assignment uniquely determines the auxiliary prefixes. Projection and prefix evaluation are inverse witness maps: **bijective**. Both constructions take O(n+m+L+S) including declared-universe bookkeeping/output, and O(m+L+S) output objects.

Derivation: each long clause contributes `s=w−3` gates. Decision chain: s+1 clauses, 3(s+1) literals. Full gates: 3s+1 clauses, 7s+3 literals. Subtract the original one clause and w literals, giving increases `(s,2s)` or `(3s,6s)` respectively. Repetitions and opposite literals do not invalidate the unique gate evaluation.

**Witness-count counterexample:** `(a∨b∨c∨d)` has 15 assignments. Its decision encoding `(a∨b∨¬z)∧(z∨c∨d)` has 24: z=false gives 12, z=true gives 12. Nine originals have two extensions; six have one. The full equivalence encoding has 15. This is checked by independent truth-table enumeration in [test_lab.py](tests/test_lab.py).

These are two size/counting tradeoffs, not a proof of the best possible CNF→3-CNF construction. Shared subexpressions, polarity analysis, and specialized input restrictions merit separate variants.

### R03. Width-at-most-three SAT → CNF-SAT

Inclusion, no object changes: `(n',m',L')=(n,m,L)`. **Bijective.** Reject a source clause wider than three instead of silently accepting an invalid source instance.

## Boolean, graph, and set constructions

### R04. Circuit-SAT → CNF-SAT by full gate equivalences

Acyclic circuit with n declared inputs, g₂ two-input AND/OR gates, g₁ NOT gates; no constants, one designated output. Give every gate a variable. AND `z↔a∧b` uses `(¬z∨a),(¬z∨b),(z∨¬a∨¬b)`; OR uses the dual clauses; NOT uses `(z∨a),(¬z∨¬a)`. Assert the output in one unit clause.

Exact raw vector: `(n+g₂+g₁, 3g₂+2g₁+1, 7g₂+4g₁+1)`. O(n+g₂+g₁) construction. **Bijective for input assignments**, even for gates disconnected from the designated output, since they are still fully defined. One-direction implications generally lose this property. Constants or larger fan-in change the vector and need separate records.

### R05. Clique ↔ independent set by graph complementation

For simple undirected G, output its complement and preserve k. `(v',e',k')=(v, C(v,2)−e, k)`. A subset is a clique in G iff independent in the complement. **Bijective** for either exactly-k or ≥k conventions, provided both ends use the same one. O(v²) construction for explicit edges; complement views can defer materialization but are a different representation scenario.

### R06. Independent set ↔ vertex cover by complementing witnesses

Keep G; map threshold `k ↦ v−k`, and `S ↦ V\S`. Independent subsets of size≥k correspond exactly to vertex covers of size≤v−k. **Bijective.** `(v',e')=(v,e)`, shared-instance view O(1) plus threshold/witness bookkeeping, copied adjacency O(v+e). Exact-k maps to exact-(v−k), not to ≤(v−k).

### R07. Clique → vertex cover directly

Output the graph complement and threshold `v−k`; decode by complementing the selected vertices. `(v',e',k')=(v,C(v,2)−e,v−k)`. **Bijective** for clique≥k versus cover≤v−k. This is one direct construction, although its proof uses two elementary equivalences. No intermediate independent-set instance is built. Reverse direction uses the same graph/witness complement operation with the corresponding threshold.

### R08. Vertex cover → set cover

Universe = labeled edges. For each vertex create one indexed set of its incident edges, including empty sets for isolated vertices. `(U',t',I',k')=(e,v,2e,k)`. Choose exactly the sets corresponding to the selected vertices. **Bijective** for covers of size≤k. O(v+e) construction. Deduplicating equal incidence sets would destroy the count; dropping isolated-vertex sets also changes qualifying-witness counts.

### R09. Set cover ↔ hitting set by transposition

From set-cover sets S₁,…,S_t over U elements, make a hitting-set universe of t set IDs and one constraint `{j : u∈S_j}` per element u. `(U',t',I',k')=(t,U,I,k)`. Same chosen IDs, **bijective** for ≤k. Empty constraints preserve a no-instance. Empty original sets become unconstrained universe elements and must be retained. O(U+t+I) construction. Reverse direction is the same incidence transpose.

### R10. Independent set → set packing

Universe = graph edges; indexed set S_v contains the edges incident to vertex v. Two distinct sets intersect exactly when their vertices are adjacent. `(U',t',I',k')=(e,v,2e,k)`. Preserve empty sets and distinct IDs. **Bijective** for qualifying subsets of size≥k. O(v+e).

### R11. 3-SAT → clique via literal occurrences

One vertex per literal occurrence. Join two vertices from different clauses exactly when their literals are not complementary. Threshold m. Let C be the number of complementary occurrence pairs across distinct clauses. Then `v'=L`, `e'=Σ_(i<j) wᵢwⱼ−C`, `k'=m`. O(L²+m) construction. A clique of size m chooses one consistent literal from every clause. Empty conjunction/empty clauses need the explicit empty-graph/k=0 convention.

**Decision-only.** Even with every variable occurring, counts disagree: the formula `(x∨y)` has three assignments but two size-one cliques. Literal choices also multiply when several literals in a clause are true. A clique can be completed to an assignment, but a deterministic completion need not reach every source witness. This is why a generic decision-reduction interface cannot require a witness bijection.

### R12. Normalized CNF-SAT → binary ILP directly

Assume no repeated variable or complementary pair in any clause. For each clause emit `Σ_(positive x) x − Σ_(negative x) x ≥ 1−q`, where q is its number of negative literals. Exact vector: n Boolean variables, m inequalities, L coefficient incidences, coefficients ±1, RHS values `1−q`. **Bijective**, identical assignment vectors. Empty clause gives `0≥1`. O(n+m+L) word work; RHS bit length ≤1+ceil(log₂(w+1)) with a sign convention. Tautologies/repeated literals require a documented normalization pass or a different raw coefficient accounting.

### R13. Set cover → binary ILP

One Boolean x_j per indexed set. For each universe element emit `Σ_(j:u∈S_j)x_j≥1`; add `Σ_j x_j≤k`. Exact: t variables, U+1 rows, I+t coefficient incidences before simplification. **Bijective** for all selected subfamilies of size≤k. O(U+t+I). Empty sets stay as variables in the cardinality row.

## Hamiltonian constructions and symmetry

### R14. Directed Hamiltonian path → position CNF

For v≥1, let x_(u,p) mean vertex u occupies position p. Enforce exactly one position per vertex and exactly one vertex per position using one positive clause plus all binary pairwise exclusions for each group. For each ordered **distinct** nonarc (u,w) and each p=1,…,v−1 emit `(¬x_(u,p)∨¬x_(w,p+1))`. Set `q=v(v−1)−a`.

Exact raw vector:

```
n' = v²
m' = 2v + 2v C(v,2) + (v−1)q
L' = 2v² + 4v C(v,2) + 2(v−1)q
```

**Bijective for ordered directed paths.** Encode the permutation matrix; decode positive entries in position order. To require endpoints s,t, add two unit clauses (also count both if v=1). O(v³) worst-case construction, with output-sensitive transition generation after adjacency lookup preparation. Self-transition clauses are redundant under all-different and deliberately omitted. Empty graph uses a separate explicit constant convention.

### R15. Directed Hamiltonian cycle → rooted position CNF

For v≥2 use the same exactly-one constraints, forbid distinct nonarcs at all **v cyclic transitions**, and assert x_(r,1) for a fixed vertex r. With q as above:

```
n' = v²
m' = 2v + 2v C(v,2) + vq + 1
L' = 2v² + 4v C(v,2) + 2vq + 1
```

**Bijective for directed cycles modulo rotation.** Dropping the root unit yields exactly v target assignments per source cycle. Reversal is not quotiented for digraphs. v=0,1 require separate definitions; do not apply this formula as a correctness claim to loop-free singleton cycles.

### R16. Undirected Hamiltonian cycle → orientation-canonical position CNF

For v≥3, use R15's direct cyclic construction with each undirected edge allowed in both directions, so `q=v(v−1)−2e`. Fix root r in position 1. To identify reversal impose `vertex_at_position_2 < vertex_at_position_v` using numeric labels. Emit `(¬x_(u,2)∨¬x_(w,v))` for every unordered pair of nonroot labels with u>w.

Relative to R15's formula add `C(v−1,2)` binary clauses and `2C(v−1,2)` literal occurrences. **Bijective for undirected edge-set Hamilton cycles.** Without these orientation clauses the rooted encoding has factor two; without rooting and orientation it has factor 2v. Exact output counts are for unsimplified emitted clauses, even if some are already implied or duplicated by transition prohibitions.

### R17. Undirected Hamiltonian cycle → metric TSP

For v≥3, form a complete graph on the same vertices, weight 1 for original edges and 2 for nonedges; set budget B'=v. `(v',e')=(v,C(v,2))`, weights in {1,2} (two bits suffice), budget bit length floor(log₂v)+1. Every tour has v edges, so a tour costs≤v exactly when all its edges are original. Triangle inequality holds since every edge is≤2 and any two-edge walk costs≥2. **Bijective** when both sides count undirected tours modulo rotation/reversal. O(v²) construction. This does not turn arbitrary metric-TSP instances back into Hamiltonian graphs by simple thresholding.

### R18. Directed Hamiltonian cycle → undirected Hamiltonian cycle

For a simple loop-free digraph with v≥2, replace vertex u by a path `u_in—u_mid—u_out`. Replace each arc (u,w) with undirected edge `{u_out,w_in}`. Exact `(v',e')=(3v,2v+a)`. O(v+a). Middle vertices have degree two, so every Hamilton cycle traverses each entire vertex path. Cross edges force a consistent direction through all such paths, up to reversing the undirected traversal.

**Bijective** for directed cycles modulo rotation versus undirected cycles modulo rotation/reversal. Do not multiply by two for choosing an orientation of the same undirected edge set. The v=1 case is handled separately because cycle conventions differ.

### R19. Hamiltonian path → Hamiltonian cycle by universal vertex

Undirected, v≥2: add a fresh vertex joined to every original vertex, giving `(v',e')=(v+1,e+v)`. Removing the fresh vertex gives a spanning path. **Bijective** for paths modulo reversal versus undirected edge-set cycles. If paths are ordered, there are two source witnesses per resulting cycle.

Directed, v≥1: add a fresh vertex and all 2v arcs to/from originals, giving `(v',a')=(v+1,a+2v)`. Removing it gives an ordered directed path. **Bijective** for directed cycles modulo rotation. O(v+e) or O(v+a). The directed and undirected constructions are separate variants of this record.

## Numeric and encoding constructions

### R20. Subset sum → 0/1 knapsack

For nonnegative a_i and target T≥0, give each indexed item weight and profit a_i. Set capacity and minimum profit both T. A subset qualifies iff its sum is exactly T. **Bijective.** Exactly n items, weight/profit bit payload `2Σ bit_length(aᵢ)`, two thresholds equal T; zero's encoding convention fixed separately. O(input bit length) copying. Knapsack with only one inequality is not this target.

### R21. Positive subset sum → positive partition, with count preservation

Let A=Σa_i with all a_i>0 and 0≤T≤A. Add two **indexed** marker items `b=A+1`, `c=2A+1−2T`. Their values are positive. Total sum becomes `2(2A+1−T)`; half H=`2A+1−T`. Neither side of an equal partition can contain both markers, because b+c>H, or neither marker, because A<H.

In the unique side containing marker c, the original items must sum to T. Thus source subsets correspond bijectively to **unordered** equal bipartitions. Exact: n+2 items, two extra bit lengths `bit_length(A+1)+bit_length(2A+1−2T)`, unchanged original item payload. Maximum marker≤2A+1. Out-of-range T maps to a fixed no-instance, e.g. items (1,2). O(input length plus multi-integer summation bit cost). If source zeros are admitted, the target must also admit them or use a separate construction.

### R22. Exact cover → binary ILP

One Boolean per indexed set. For every universe element u emit `Σ_(j:u∈S_j)x_j=1`. Exact: t variables, U equality rows, I coefficient incidences. If target permits only ≤ rows, replace every equality by two inequalities: 2U rows and 2I incidences. **Bijective.** Empty sets remain independent selectable IDs; whether the intended exact-cover relation permits these must be fixed at both ends. O(U+t+I).

### R23. Labeled k-coloring → one-hot CNF

For k≥1, one x_(u,c) per vertex/color. For each vertex emit one positive k-clause and C(k,2) binary exclusions. For each edge and each color forbid both endpoints using that color. Exact:

```
n' = vk
m' = v + v C(k,2) + ek
L' = vk + 2v C(k,2) + 2ek
```

**Bijective for labeled colorings.** O(vk²+ek) output work. This is polynomial for explicit k≤v, or fixed k. If k is given in binary and may be enormous, vk need not be polynomial in the input bit length; restrict the node or use a different encoding. Capping k at v preserves decision but changes counts and is not a parsimonious preprocessing step.

### R24. 3-SAT → subset sum by carry-free digits

Use n variable columns and m clause columns in base **7**. For each variable create two indexed numbers, one for each truth choice: digit 1 in its variable column, and in each clause column the number of occurrences that choice satisfies. For each clause add two slack items, with digits 1 and 2 in its clause column only. Target digits are 1 in variable columns and 4 in clause columns.

Widths are≤3, including repetitions/tautologies. Even selecting all numbers contributes at most 3 literal occurrences plus 3 slack to any clause column, so no digit can carry. Variable columns force exactly one choice. A clause with t true occurrences can reach 4 iff t≥1; its slack sum `4−t∈{1,2,3}` has a unique representation using the indexed 1/2 items. Empty clauses cannot reach 4. Therefore **bijective** for full assignments versus indexed subsets. Unused declared variables still have two distinct choice items, even when those numbers have equal values.

Exact structural counts: `2n+2m` items, `d=n+m` digit positions, and `2n+L+2m` digit-contribution increments. Let D be the sum, over clauses, of the number of distinct signed literals in that clause. There are `2n+D+2m` nonzero item-digit positions; D=L if clauses have no repeated literal. Each item and target has at most `ceil(d log₂7)` bits for d>0; **that is a bit-length upper bound, not an exact aggregate bit count**. Exact aggregate is the sum of actual integer bit lengths. For n=m=0, use empty items/target 0. Dense representation has O((n+m)²) bits. Construction time includes assembling big integers. This construction is not claimed optimal in item count, radix, or bit length.

## Pareto scenarios: what “optimal for some sizes” means

Adopted policy: keep every construction with a relevant nondominated scenario and remove a certified everywhere-worse alternative under the same contracts. [frontier.py](frontier.py) supplies a conservative exact-polynomial filter for independent nonnegative n,m. It removes 5n+4m in favor of 4n+3m and records the coefficient proof. Crossing expressions and time/space tradeoffs remain. A failed coefficientwise comparison means “not certified,” not “proved incomparable”; constrained regions need separate feasibility/dominance proofs.

Compare only reductions with compatible source, target, representation, counting semantics, and preconditions. If scalar costs are `f=4m+3n` and `g=2n²+m`, then:

```
f ≤ g  iff  3m ≤ 2n²−3n.
```

Report that region intersected with feasible n,m, including equality. Do not substitute a density relation unless the problem promises it. For vector costs, discard a candidate only when another is no worse in **every declared objective throughout the claimed scenario** and strictly better somewhere relevant. A time/space/bit-size tradeoff can keep both candidates. Different multiplicity contracts remain separate frontiers.

Useful scenario axes: sparse/dense graphs; bounded clause width; bounded occurrence; planar/degree-preserving gadgets; variable versus clause minimization; identifier/number bit lengths; propagation completeness; treewidth/pathwidth; incremental reuse; projected versus ordinary counting; bounded memory; solver-specific total runtime. Prove comparison regions when possible, otherwise mark sampled evidence. “Nondominated in this registry” never means globally best known without a dated literature audit.

## Literature extraction queue

The following are **leads**, not audited parsimonious constructions or exact counts:

| Family | Immediate task / source |
|---|---|
| SAT/3-SAT/1-in-3-SAT | Audit both textbook and counting-preserving variants; [Schaefer](https://doi.org/10.1145/800133.804350). |
| SAT → Hamiltonian path/cycle | Audit every entry/exit gadget against all tiny boundary assignments; [Erickson](https://jeffe.cs.illinois.edu/teaching/algorithms/), [Bartlett](https://arxiv.org/abs/2506.12255). |
| SAT → cover/independent set/exact cover | Distinguish maximum/minimum-cardinality solution relations from threshold-witness relations. |
| X3C ↔ 3DM and packing | Track ordering of triples, duplicate IDs, and slack choices. |
| Vertex cover → directed feedback problems | Recover original directed variants; count deletion subsets, not topological orders. |
| Coloring → SAT and SAT → anchored coloring | Audit labeled/orbit multiplicities; arbitrary raw labeled targets can be impossible. |
| SAT → subset sum/partition/knapsack | Record digit/bit cost and unique slack, not only item count. |
| Cardinality → CNF | Pairwise, sequential counters, totalizers, sorting/cardinality networks, binary adders; [Sinz](https://www.carstensinz.de/techreports/CardConstraints.pdf). |
| TSP/Steiner/scheduling → SAT or ILP | Separate feasible objects from multiple schedule/tree/certificate representations. |
| #SAT ↔ permanent / reliability | [Valiant](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/Valiant_permanent.pdf); preserve Turing/arithmetic reduction type. |

[Bartlett's 2025 thesis](https://arxiv.org/abs/2506.12255) advertises 46 reductions across 30 subset-search variants. It is a valuable extraction queue, not a substitute for checking the exact relation or a complete survey. Its minimum/maximum-cardinality nodes must not be silently substituted for our threshold decision/counting nodes. Do not import all of its claims as verified records without independent review.

## Counting obstructions that affect the square

**Raw labeled three-colorings cannot be a universal parsimonious target.** For any nonempty vertex set, cyclic permutation of three color labels acts freely on proper colorings, so their number is divisible by three. An empty graph has one coloring. A declared one-variable empty CNF has two assignments. No graph under this raw three-coloring relation has two colorings. This is a direct unconditional count obstruction, not a missing gadget. Anchored/precolored colorings or counts modulo symmetry define different target nodes.

**Decision-in-P targets are separate.** A polynomial SAT→2SAT or SAT→perfect-matching decision reduction would imply P=NP. #P-completeness of a counting counterpart under other reductions does not supply that decision reduction.

**Symmetry breaking can destroy parsimony.** Unrooted ordered cycle encodings, bin/processor labels, graph embeddings, and identical indexed items all create multiplicities. Quotienting them changes the witness relation. Record and test the change rather than dividing by an assumed constant when stabilizers might vary.

**Gate policy:** documenting any of these obstructions does not unlock expansion. The square stays frozen until the existing relation has the required ordinary parsimonious implementation and evidence, or the user explicitly adopts a different node specification. No factor, projected count, or reference composition silently substitutes for parsimony.
