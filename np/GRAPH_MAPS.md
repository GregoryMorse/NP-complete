# Lists, precoloring, and graph mappings

Ranks 39–43 share [models and native search](families/graph_maps.py), [constructions](transforms/graph_maps.py), [independent size accounting](encodings/graph_map_sizes.py), and [portable counted cases](fixtures/graph_maps.json). They expand the selected family set independently of the contiguous ranked prefix. The constructions below are locally derived and tested; this is not a claim of a new published reduction or a globally smallest encoding.

## Exact relations

| ID | Input and witness |
|---|---|
| `list-3-coloring` | A simple undirected graph and one subset of labeled colors `{0,1,2}` per vertex. Empty lists are valid NO instances. Count full color vectors. |
| `precoloring-extension-3` | A simple undirected graph and a partial assignment of labeled colors. An inconsistent partial assignment is a valid NO instance. Count full extending color vectors. This totalizes the usual proper-partial-coloring promise. |
| `graph-homomorphism` | Two loop-free simple graphs, pattern **G** and host **H**, with the same explicit direction flag. Count full labeled edge-preserving maps G→H. |
| `subgraph-isomorphism` | Same input, but the map is injective. Count embeddings, including distinct pattern automorphisms. |
| `induced-subgraph-isomorphism` | Same input, preserving both adjacency and nonadjacency, in both directions for digraphs. Count full injective embeddings. |

The mapping model supports both directed and undirected inputs. **The exact incoming construction here emits DAGs.** This establishes the general direction-tagged relation; it does not establish an exact incoming reduction to an undirected-only restriction. The smaller count-recoverable construction emits undirected graphs. Unranked undirected-only aliases retain their own pending equivalence/construction audit.

All mapping inputs record `n_G,m_G,n_H,m_H,directed,loops,injective,induced,count_images` and vertex-ID widths. The stored witness width is `n_G*max(1,bit_length(n_H-1))`. Image sets and unlabelled occurrences are separate counting problems. Empty pattern graphs have the single empty map, including into an empty host; a nonempty pattern cannot map into an empty host. Isolated vertices remain part of the instance.

## Coloring constructions

SAT→precoloring reuses the checked unique-extension palette OR graph. Its three fixed-palette edges are redundant and removed; unused isolated fixed palette vertices are also removed. If the original graph has `(N,M)` vertices/edges, the result has `(N-U,M-3)` and `3-U` precolored vertices. An empty source clause uses `U=0`. Otherwise

`U = 3 - [m>0] - [sum_clauses max(width-1,0)>0] - [n>0]`.

This handles no variables, no clauses, unused variables, all eight three-variable clauses, repeated literals and tautologies. Each Boolean witness fixes every helper color uniquely. The detailed base palette counts remain in [the formula ledger](REDUCTION_FORMULAS.md).

Precoloring→lists keeps the graph and replaces each fixed color by a singleton list. For `f` fixed vertices the list payload has `3n-2f` entries. Lists→precoloring fixes singleton vertices in place and connects every two-color-list vertex to a reference fixed to its forbidden color. It reuses an existing singleton reference when possible, adding only missing references. If `b` references are new, `n'=n+b`, `f'=singletons+b`, and `m'=|E union reference_edges|`. New reference colors are unique, so this is a raw bijection. An empty list emits a fixed conflicting edge with two precolored endpoints. No palette triangle is necessary.

Both coloring relations map directly to binary CSP: the same variable/color vector, explicit allowed domains, and one inequality table per edge. A pair of endpoint domains has `d_u*d_v-|D_u intersect D_v|` allowed rows. No intermediate SAT conversion is needed.

## An ordinary bijection from finite CSP to graph mappings

First remove complete tables. This removes no witnesses: a complete table contributes exactly one compatible row for each original assignment. Detect empty domains/tables before this step; these emit one pattern vertex and an empty host, with zero witnesses. These are local syntactic shortcuts, not calls to a counting oracle.

Let `n` be the number of original variables and `c` the number of remaining tables. Define

`s=n+c`, `D=sum domain_sizes`, `T=sum allowed_row_counts`,
`I=sum table_arities`, `E=sum(table_arity*allowed_row_count)`.

There is one type for each variable and each remaining table. If `s=0`, both graphs are empty. If `s=1`, the pattern is one isolated vertex and the host consists of the candidate values of that block. Both cases are raw bijections without scaffolds.

For `s>=2`, put `A=3+τ(n+T(τ(c)))` and `L=A-1`, where `T(x)=x(x+1)/2` and `τ(y)` is the least `x` with `T(x)≥y`. Both graphs contain the directed spine `a_0→...→a_L`. Each type has a distinct attachment pair `(i,j)` with `j-i≥3`, and its vertices attach as `a_i→x→a_j`. Every variable start precedes every table start. The pattern has one vertex per type. The host has one per domain value and one per allowed table row. Pattern variable→table arcs express incidence and host value→row arcs express coordinate agreement. The full output counts are

| Field | Exact value |
|---|---|
| `n_G` | `A+s` |
| `m_G` | `L+2s+I` |
| `n_H` | `A+D+T` |
| `m_H` | `L+2(D+T)+E` |
| direction / loops | directed / false |

**Why every map is typed.** Give spine vertex `a_i` level i and a candidate starting there level i+1. Every arc increases level, and leaving a candidate for its finishing anchor skips a level. A walk of length L must traverse every level by unit steps and end at an anchor. It therefore stays on the spine and fixes each anchor. The attachment gap prevents a two-edge path consisting entirely of anchors, and the two endpoint identities force a candidate in the correct block.

**Why witnesses are in bijection.** Original variable images choose the assignment. Every constraint image is the unique allowed row matching that assignment. Conversely these choices yield the full map, including the fixed spine. Different types occupy disjoint blocks, so every homomorphism is injective. Between selected vertices there are exactly the pattern's anchor and incidence arcs, so every such map is also induced. Thus the same graph pair is bijective for all three mapping relations. The encoder and decoder establish inverse laws; this is stronger than a sampled equality of counts.

## A smaller map with exact factorial recovery

Keep the same active blocks, of sizes `d_1,...,d_s`; put `V=D+T`. The pattern is `K_s`. The undirected host has candidates partitioned by type. Join every pair from different blocks, except incompatible variable-value/table-row pairs. There are no edges within a block. Its output vector is

`n_G=s`, `m_G=s(s-1)/2`, `n_H=V`,

`m_H=(V²-sum_i d_i²)/2 - sum_j q_j*sum_(v in scope_j)(d_v-1)`.

A size-s clique chooses exactly one candidate per type. Those choices encode exactly one satisfying original assignment, including its unique matching table rows. All s! orders of these candidates are valid labeled pattern maps. This holds for homomorphisms as well as both embedding variants: a loop-free clique map is automatically injective and induced. Therefore

`#target = factorial(k_clique) * #source`,

where `k_clique=s`, except the fixed local-false shortcut has `k_clique=1`. The zero- and one-block fibers are 1. For two independent Boolean variables, the exact scaffold gives 4 maps; the compact construction gives 8 maps and division by 2 recovers 4. This same source is used by the mandatory strict/comparator audit.

The factor is calculated from the instance and a whitelisted algebraic contract, never inferred from observed counts. Composed routes carry a stage-by-stage factor program, independently checked against their target sizes. `csp_graph_map_choices` keeps the exact construction and the compact alternative only when the latter strictly reduces total vertex count. The compact host can have more edges; vertex reduction is not a claim of dominance in every measure.

## Direct mapping-to-CNF size tradeoffs

The direct encoder handles the input graphs, including arbitrary labels, without reconstructing the CSP scaffold. Put `n=n_G`, `h=n_H`, and `b=ceil(log2 h)` when `h>1`. Local true/false cases emit zero variables. Otherwise a mapping uses one of:

| Domain representation | Added variables per vertex | Clauses per vertex | Literal occurrences per vertex |
|---|---:|---:|---:|
| One-hot with pairwise exclusions | `h` | `1+binom(h,2)` | `h²` |
| One-hot, functional prefix with terminal exactly-one-of-three (`h>=4`) | `2h-3` | `4h-8` | `9h-18` |
| Binary | `b` | `b-popcount(h-1)` bound clauses | sum of bound-clause lengths |

Binary bound clauses contain a zero bit j of `h-1` negated, together with the negations of higher bits that are 1 in the bound. Their lengths are `1+number_of_higher_set_bits`. They enforce an unsigned value at most `h-1` without auxiliaries. Powers of two need no bound clauses. Repeated or signed literal inputs to the helper are tested separately.

For each constrained pattern pair, let q be the number of allowed ordered host pairs and `F=h²-q`. The one-hot forbidden form uses F binary clauses. The support form defines q AND outputs and requires at least one: q auxiliaries, `3q+1` clauses and `8q` occurrences. Binary forbidden clauses have width `2b`; its support form has q functional mismatch-OR outputs and a support clause: q auxiliaries, `q(2b+1)+1` clauses and `q(6b+2)` occurrences. All gates have full definitions, giving a unique auxiliary extension.

For 3CNF a clause of width w>3 adds `w-3` variables, `3(w-3)` clauses and `6(w-3)` occurrences. The one-hot terminal-three form avoids a redundant terminal OR, and is used automatically for h>=4. An independent arithmetic backend counts every emitted gate/clause and checks the complete destination vector.

`graph_map_cnf_frontier` compares actual `(variables,clauses,occurrences,width)` vectors and removes dominated outputs among six presets. Integer one-hot counter quotas and per-arc-tag support quotas expose mixed alternatives. The helper does not enumerate every mixture or prove a literature-wide optimum. Indexed exact cover and X3C now share this kernel too; their formulas and crossover tests were updated explicitly. See [the set/matching wave](SET_MATCHING.md).

## Native techniques and transfer

The native map engine combines arc supports, DAG prefix/suffix path bounds, and a global all-different constraint for injective variants. Matching plus forced-edge matching checks removes values absent from every complete matching. The latter implements the support criterion directly; it is a readable reference, not the faster SCC implementation of Régin's algorithm. [Régin P61 and graph-search donors P84](PAPERS.md) remain the source trail. Every pruning step is checked against independent full mapping/permutation enumeration on small inputs.

Complete pattern graphs reduce native counting to exact-size clique counting, multiplied by the factorial of the pattern order. Disjoint free domains multiply directly, without enumerating their Cartesian product. A 100-variable Boolean CSP has `2^100` exact DAG maps and `100!*2^100` compact clique maps; recovering the count needs no enumeration of those witnesses.

A raw cycle-pattern homomorphism is a closed walk in H, so its count is `trace(A_H^length)`. Spanning injective cycle patterns instead reuse the native Hamiltonian counter, restoring n labeled rotations for a directed cycle and 2n rotations/orientations for an undirected one. Induced embeddings additionally reject extra host edges. A six-cycle mapping into itself has **132 homomorphisms, 12 embeddings, and 12 induced embeddings**. Dividing arbitrary homomorphism counts by 2n would be incorrect. The labeled encoders and native model enumerators preserve this distinction.

These are concrete transferred kernels, not a claim that all SAT propagation, learning or heuristics have been transferred. Exporting their assumption-dependent reasons to SAT and competitive benchmarks remain further work.

## Verification and example provenance

The 17 family test methods cover all 4,233 small list-coloring inputs, 549 precolorings, 15,132 small graph-pair/kind inputs, all 689 small matching-domain vectors, all 256 ternary Boolean table relations, and 16,848 tiny direct-CNF encoding audits. Additional cases check malformed inputs, signed/duplicate literals, local false/true cases, full three-variable clause sets, 128-bit domain labels, mixed encoding quotas, count-factor tampering, cycle counts, large independent domains, relabeling and independent target oracles. Native model sets, counts, witness inverses, fibers and exact parameter vectors are checked separately.

See [tests](tests/test_graph_map_family.py), [CNF/factor tests](tests/test_graph_map_encodings.py), [native transfers](tests/test_graph_map_transfers.py), and [hashed family evidence](results/family_graph_maps.json). Portable fixtures are hand-derived project cases checked by independent enumeration. The closure grid exercises positive and negative endpoint cases in both count conventions. [Benchmark sources](BENCHMARKS.md).

## Lean proofs and scope

- Six `GM05E` adapters preserve ordinary counts in both witness directions. The proof pins the directed anchor path, forces each non-anchor image into its typed block, then reconstructs the uniquely determined tuple at each active constraint. Complete tables are removed, and checked contradictions use a one-vertex pattern and an empty host. [Exact adapters](formal/NPFormal/GraphMap/OrderedGraphMap.lean), [witness reconstruction](formal/NPFormal/GraphMap/IncidenceWitnesses.lean).
- The six `GM05F` adapters give an ordinary model bijection with source solutions paired with ranks in `Fin(s!)`, where `s` is the number of variable and active table blocks. A checked contradiction uses divisor one. Lean counts the actual pattern and host edges by counting unordered cross-block pairs and removing incompatible incidences. When `s≥2` and the local contradiction test passes, both graph orders strictly decrease compared with the shared-anchor exact output. The two edge inequalities decide componentwise dominance on this branch. [Model ranks](formal/NPFormal/GraphMap/PermutationRanks.lean), [factorial destination vector](formal/NPFormal/GraphMap/CompactEdgeArithmetic.lean).
- Three `GM06` adapters have ordinary graph-to-binary-CSP witness bijections, with distinct labels for injective modes and both ordered arc tests on directed inputs. Induced mode checks nonedges as well. Lean proves the destination variable, domain, scope and tuple-list shapes. [Binary-table construction](formal/NPFormal/GraphMap/GraphMapTables.lean).
- Every false instance in these formats needs a nonempty pattern, and the one-vertex pattern with an empty host attains the false-format minima. Lean proves the exact adapter's orders and edge counts in every branch. The shared layout minimizes all four in the class with distinct two-attachment pairs, gap at least three and separated variable/table starts. [Count and scope](formal/NPFormal/GraphMap/OrderedGraphSizes.lean), [ordered attachment minimum](research/graph_mapping_attachments.md).
- All 30 `GM07` adapters have ordinary witness inverses, exact counts and complete SAT parameter vectors, including local true and false outputs. The one-hot proofs cover direct SAT, compact SAT and compact 3SAT with both relation encodings. A support term adds one defined AND output for an allowed host pair. The terminal-three compiler preserves the emitted guard and OR-gate order. Each independently compiled pair requires one exclusion per forbidden host pair within the binary-exclusion class. The helper-free one-hot domain attains the local clause and literal minima. [Direct sizes](formal/NPFormal/GraphMap/GraphMapOneHotCosts.lean), [one-hot support sizes](formal/NPFormal/GraphMap/GraphMapOneHotSupportSizes.lean), [terminal-three compiler](formal/NPFormal/CSP/TerminalOneHot.lean).
- The binary proofs cover both SAT widths and both relation preferences. The unsigned bounds use the bit pattern of `h-1`. The support branch reserves the mismatch-OR output before allocating any width-three prefix bits, and the proof preserves the reserved coordinate. The per-pair selector attains a nondominated helper, clause and occurrence vector among its two implemented layouts. [Word and mismatch proofs](formal/NPFormal/GraphMap/BinaryGraphWords.lean), [closed size vector](formal/NPFormal/GraphMap/BinaryPlanSizes.lean), [selector scope](formal/NPFormal/GraphMap/BinaryPlanRows.lean).
- The typed route compiler verifies 51 registered exact compositions, including nine graph-to-Subset Sum, Knapsack and Partition compositions through binary 3SAT. The six direct factorial adapters and the 30 direct CNF adapters have separate coverage records. Broader graph layouts, route optimality and solver-state refinement remain open. [Route proofs](formal/NPFormal/GraphMap/RegisteredGraphMapRoutes.lean), [canonical receipt](formal/verification.json).

## Graph isomorphism with affine finishes

`solve_isomorphism(left, right, count=True)` returns an isomorphism and the exact number of labeled maps. It accepts simple directed or undirected graphs and optional shared integer colors. It refines the two colorings together using neighbor-color multisets. At a stable node it either finishes algebraically or individualizes one vertex and separately considers each image in the corresponding target class. Set `affine_cell_limit=0` to compare with refinement and individualization alone. The default local enumeration limit is four vertices per class. [Solver](graph_isomorphism.py)

For each class, the solver decorates the ordered vertex pairs with their adjacency and the colors of their common out-neighbors. Every isomorphism preserving the current colors preserves this decoration. If a decorated class has one map $f$, all local maps are $f$ composed with automorphisms of the source decoration. The solver enumerates that group within the size cap and checks that every element squares to the identity. Such a group is abelian and has binary coordinates under composition. This detects a two-dimensional group acting on a four-vertex class in the uncolored fixture.

For a pair of classes, the two local groups act on their adjacency block. The choices carrying one block to the other form either an empty set or a translate of the subgroup fixing the block. Constant parity equations describe this translate exactly. The solver combines those equations over all blocks by binary Gaussian elimination. If the system is consistent, its rank $r$ on $d$ coordinates gives $2^{d-r}$ labeled isomorphisms. A solution fixes a unique local map per class. Branch counts add because different choices for the individualized vertex are disjoint. The Lean lemmas state the transporter identity and closure of the block stabilizer under composition. [Lean lemmas](formal/NPFormal/GraphMap/AffineTransport.lean)

| Fixture | Vertices | Labeled maps | Refinement nodes | Affine profile nodes |
| --- | ---: | ---: | ---: | ---: |
| Uncolored flip classes | 11 | 4 | 7 | 1 |
| Uncolored CFI on $K_4$ | 40 | 192 | 377 | 185 |
| Uncolored CFI on $K_4$, one twist | 40 | 0 | 377 | 185 |
| Colored CFI on prism of size 8 | 160 | 512 | 1,023 | 1 |
| Colored CFI on prism of size 8, one twist | 160 | 0 | 1,023 | 1 |
| Colored CFI on prism of size 64 | 1,280 | $2^{65}$ | | 1 |
| Colored CFI on prism of size 64, one twist | 1,280 | 0 | | 1 |

The colored fixtures preserve a color for each base-edge port pair and each four-vertex middle class. On a connected cubic base with $m$ edges and $n$ vertices, the untwisted colored fixture has $2^{m-n+1}$ automorphisms. The shared edge flips obey one even-parity equation per vertex, and the binary incidence matrix has rank $n-1$. A single twist makes the sum of the local right-hand sides odd, so the twisted pair has zero color-preserving isomorphisms. These fixtures use the classical Cai, Furer, and Immerman construction. Bounded color multiplicity already has polynomial-time algorithms. Here, larger or nonbinary residual classes can still require search. [CFI paper](https://doi.org/10.1007/BF01305232), [Luks's algorithm](https://ix.cs.uoregon.edu/~luks/iso.pdf)

Tests compare every pair of directed graphs on up to three vertices and undirected graphs on up to four vertices with full permutation enumeration. They also verify counts and witnesses after relabeling the four-vertex and colored CFI fixtures. The benchmark checks the returned isomorphism and reports root finishes, branch counts, and solver times. [Tests](tests/test_graph_isomorphism.py)

```powershell
python -B -m np.tools.benchmark_graph_isomorphism --compare-refinement --prism 4 6 8
python -B -m np.tools.benchmark_graph_isomorphism --prism 32 64
```

### Worst-case bounds and larger color classes

Babai proved a deterministic quasipolynomial bound for general graph isomorphism. A November 2026 preprint by Hajiaghayi and JafariRaviz claims a deterministic $n^{O(\log d)}$ bound in terms of maximum degree $d$, giving $n^{O(\log n)}$ in general. Its analysis retains decompositions across auxiliary recursive calls so that later calls can use earlier progress. General polynomial time remains the open target. [Babai](https://arxiv.org/abs/1512.03547), [Inherited decompositions, v2](https://arxiv.org/abs/2611.01399v2)

`solve_isomorphism` now uses separating rows above its permutation-enumeration limit. Let $P(u,v)$ be the decorated pair signature within a class of size $s$. If for some $u$ all $s$ signatures are distinct, any signature-preserving map sending $u$ to a fixed target vertex must match the two rows entry by entry. This generates at most $s$ candidates. Checking the complete matrices takes $O(s^3)$ signature comparisons after constructing them. The Lean theorem proves that two transports with the same anchor image agree everywhere. [Lean theorem](formal/NPFormal/GraphMap/AffineTransport.lean)

The implementation verifies a first transport and checks each new relative permutation before adding it to the basis. It can skip the complete matrix comparison for products of verified generators. For a binary group with $M$ valid maps, at most $1+\log_2 M$ of the successful candidates require full verification. Failed candidates may still require checks. Each cross-class block checks its source edges and the target edge count. Gaussian elimination uses a basis of the parity equations orthogonal to the block's affine support. If every residual class has a separating row or is within the fixed enumeration limit, and every detected group is elementary abelian, the solver closes the residual instance in polynomial time, including exact counts. Nonbinary groups and oversized classes without a separating row can still require search. Set `separating_rows=False` for the previous bounded profile. [Solver](graph_isomorphism.py)

The uncolored translation rings have $s=2^d$ vertices in each of three binary-word classes and $3s+9d+1$ vertices total. A path with a leaf at one end distinguishes the coordinate pairs by refinement. The common-neighbor colors of two binary words identify which coordinates agree, so a row separates every word in its class. A valid map translates each class by a binary offset. The perfect matchings between the three classes require the offsets to agree in the untwisted case, giving exactly $s$ maps. Twisting one matching makes the three equations inconsistent.

| Uncolored case | Vertices | Maximum class | Labeled maps | Bounded nodes | Separating-row nodes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Translation ring, 3 bits | 52 | 8 | 8 | 3 | 1 |
| Translation ring, 4 bits | 85 | 16 | 16 | 7 | 1 |
| Translation ring, 5 bits | 142 | 32 | 32 | 15 | 1 |
| Translation ring, 8 bits | 841 | 256 | 256 | 127 | 1 |
| Translation ring, 8 bits, twisted | 841 | 256 | 0 | 3 | 1 |

In one paired run the 841-vertex matching case took 7.56 s with the bounded profile and 1.00 s with separating rows. The twisted case took 0.14 s and 2.59 s respectively. Rook versus Shrikhande required 113 nodes in both profiles. A separate four-clique enumeration gave eight in the rook graph and zero in the Shrikhande graph. The timings show that root closure can cost more than an early rejection by refinement.

```powershell
python -B -m np.tools.benchmark_graph_isomorphism --translation-bits 3 4 5 8 --compare-bounded
```

### What remains in the general bound

The inherited-decomposition preprint already uses affine compatibility for solvable quotients in Appendix A.6.2. Its profile recursion pays a factor of $C(M+1)^3$ per derived-series level, where $M$ bounds the number of explicitly listed objects. The stated depth can be logarithmic in the cover degree. Section 7.4 also budgets quasipolynomial work for the row terminal in addition to inherited recursion. Thus improving certificate branching alone leaves a second cost to bound. Separating rows provide a polynomial exact terminal for the binary case above. A general polynomial analysis needs to bound the cumulative work of the larger quotient cases as well. [Preprint, v2](https://arxiv.org/html/2611.01399v2)

### An exponential family for the affine search

The fixture `regular_cores_with_switches(k, arm_length=r)` gives connected, uncolored NO pairs on $n=(8+2r)k+18$ vertices, with maximum degree 18. It uses a rook graph and a Shrikhande graph as its two 16-vertex cores. Each core is 6-regular and each two distinct vertices have two common neighbors. The rook graph has eight four-cliques. The six neighbors of a vertex in the Shrikhande graph form a cycle, so it has zero four-cliques. The hub and its anchor path distinguish the core vertices as a set, so an isomorphism of the full graphs would have to map one core to the other. The fixture encodes both cores directly. [Fixture](testing/graph_isomorphism.py)

Each switch contributes a pair $P_i$ and a connector class $C_i$ indexed by two bits. The port edges match the first bit of $C_i$ to $P_i$. Adjacent connectors join by equality of their second bits. The first connector also joins the two balanced halves of the core by its second bit. These are all nonuniform blocks in one connected interaction component. A marked path gives each switch its own fixed anchor. Every anchor has a private leaf, and the hub at the start of the anchor path has unique degree 18. The leaf colors and distance along the anchor path distinguish the anchors. Their non-anchor, non-leaf neighbors identify the core and the individual port pairs. Neighbor colors then distinguish the connector classes and optional arm pairs.

Before the core is individualized, assigning an image to one $P_i$ vertex splits its connector only by the first bit. Each core vertex still sees equally many neighbors of each connector color. Within the core, rooted common-neighbor signatures distinguish at most the diagonal and the four combinations of adjacency and membership in the same or opposite half. Thus no signature row separates the 16 core vertices. More formally, the singleton anchor classes, the port pairs and connectors split by the chosen first bits, the corresponding arm classes, and the undivided core form matching equitable partitions for either image chosen at each switch. Refinement cannot distinguish the two graphs at these nodes.

The ports carry the first source labels. For an unassigned port the smallest-class rule chooses its size-two cell before a split connector or arm of the same size. The affine finish reaches the 16-vertex core and cannot close it at such a node. Consequently, with orbit pruning disabled, the solver explores a full binary prefix of depth $k$. Both graphs have the same sizes and the final instance is a NO instance, so a decision run also visits the entire prefix. This proves a lower bound of $2^{k+1}-1$ visited nodes for the specified branching rule, exponential in $n$ for fixed $r$. General exponential lower bounds for individualization and refinement are known. [Neuen and Schweitzer](https://arxiv.org/abs/1705.03283)

`orbit_pruning=True` tries a target automorphism that swaps the two images in a branch. It builds candidate pairs using adjacency to fixed vertices and to the switched pair, checks the entire edge map, and requires every current color to be preserved. Composition with that involution bijects the two sets of extending isomorphisms. The solver visits one branch and doubles its count. On the fixture with $r=0$, a swap flips the port and the first bit of its connector. All $k$ swaps are certified. After those decisions, individualizing the second bit propagates through the connector chain and leaves at most the 16 core vertices unresolved. This gives $O(k)$ search nodes and polynomial time on this family. Lean proves that the two witness sets have inverse transport maps. [Lean fiber lemma](formal/NPFormal/GraphMap/AffineTransport.lean)

An arm of length $r$ extends the port by $r$ successive pairs joined by perfect matchings. Its last pair is linked, so it creates no new leaves. A color-preserving automorphism swapping a port must swap every pair on its arm. With $r=2$, the local detector would freeze the second pair while swapping the first, so it fails to certify the switch. Both choices of port image are visited again. More generally, for any fixed support limit $L$, choose fixed $r$ such that $2(r+1)>L$. Every color-preserving automorphism with support at most $L$ then fixes each unassigned port individually. The subgroup generated by such automorphisms also fixes the ports, so this bounded-support form of orbit pruning still has an exponential search on the extended family.

| Switches | Arm length | Vertices | Baseline nodes | Certified-swap nodes |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 0 | 34 | 79 | 21 |
| 4 | 0 | 50 | 319 | 23 |
| 6 | 0 | 66 | 1,279 | 25 |
| 8 | 0 | 82 | 5,119 | 27 |
| 6 | 2 | 90 | 1,279 | 1,279 |

Positive tests relabel an isomorphic copy and compare the exact counts with and without weighted branches. The three-switch rook pair has 1,536 labeled isomorphisms in both modes. Exhaustive tests compare both modes against full permutations on every pair of directed graphs on up to three vertices and undirected graphs on up to four vertices.

```powershell
python -B -m np.tools.benchmark_graph_isomorphism --switches 2 4 6 8
python -B -m np.tools.benchmark_graph_isomorphism --switches 2 4 6 --arm-length 2
```

### A limit on reusing refinement states

Join one universal vertex to the disjoint union of the two 16-vertex cores. Compare two automorphism branches on the resulting 33-vertex graph. A port in the rook component can map to itself. Mapping it to a vertex in the Shrikhande component would require the two components below the universal vertex to be isomorphic. Both rooted branches have the same stable refinement quotient, with classes of sizes $1,6,9,16,1$ for the chosen vertex, its neighbors, the rest of its component, the other component, and the hub. The equality follows from the common core parameters and was checked against the solver. Thus a cache keyed by the refined neighbor-color quotient can conflate opposite decisions. A verified transport of the branch constraints provides a sounder equivalence.

For the inherited-decomposition approach, a sufficient polynomial-time analysis would bound the total cost of each phase, excluding its fresh recursive calls, and the multiplicity of those calls by a fixed polynomial. With fresh sizes at most $N^\gamma$ for fixed $\gamma<1$, a bound $F(N)\le N^c(1+F(\lceil N^\gamma\rceil))$ then yields $F(N)=O(N^a)$ for any fixed $a>c/(1-\gamma)$, by induction. The proof in Section 7.4 instead uses a quasipolynomial factor for the phase, which includes both inherited work and its row terminal. The branch certificates above control one form of redundant work. A uniform phase bound for general permutation actions remains open. [Inherited Decompositions, v2](https://arxiv.org/html/2611.01399v2)

### Polynomial counting through reversible matching components

`matching_propagation=True` tries a polynomial-time finish after shared color refinement. If the adjacency from class $A$ to class $B$ is a bijective matching, any color-preserving isomorphism preserves the matching and its inverse. Regard these as two labeled transitions. The construction works with directed arcs as well as undirected edges. Following transitions from one fixed vertex forces its entire matching component. Such valency-one relations are standard in coherent configurations. [Solver](isomorphism_matchings.py), [Coherent configurations](https://www.pdmi.ras.ru/~inp/ccNOTES.pdf)

To compare components, choose a shared color with the fewest possible roots and try each root of that color. Traversal in label order gives a numbered rooted component. The code records vertex colors, the full induced adjacency and the labeled transitions. The least code is canonical. Each root attaining it corresponds to exactly one automorphism from a chosen canonical root, because the transitions fix every reachable image. The Lean lemma proves this uniqueness along an arbitrary transition path. [Lean lemma](formal/NPFormal/GraphMap/AffineTransport.lean)

A node can close when adjacency between different matching components depends only on the two vertex colors. The solver checks this condition by counting edges in each cross-component color block. Edges to a stable singleton are already determined by the incoming and outgoing refinement counts. Therefore any bijection of components with the same code preserves all external adjacency. If a type has $k$ components on each side and $a$ internal maps between each pair, its contribution to the exact count is $k!a^k$. The contributions multiply. Each possible root takes a traversal and a polynomial-size code, so the finish takes polynomial time even for unbounded component sizes, arbitrarily many components, and nonabelian internal groups.

The uncolored fixtures put the generators of $S_3^d$ around cycles of matching blocks. Following each cycle forces a map to commute with left multiplication by its generator. Left multiplication acts transitively, so the internal automorphisms are precisely the $6^d$ right translations. The marker path distinguishes the block roles by refinement. Replacing one order-three generator with an order-two generator produces a non-isomorphic partner, since conjugate permutations have the same order. Copies share the fixed markers and have empty adjacency between their matching components. [Fixture](testing/graph_isomorphism.py)

| Uncolored case | Vertices | Exact maps | Matching nodes | Refinement nodes |
| --- | ---: | ---: | ---: | ---: |
| One $S_3^2$ lift | 334 | 36 | 1 | 37 |
| One $S_3^2$ lift, changed generator | 334 | 0 | 1 | 37 |
| One $S_3^3$ lift | 2,822 | 216 | 1 | Skipped |
| 100 copies of the $S_3$ lift | 3,006 | $100!6^{100}$ | 1 | Skipped |

```powershell
python -B -m np.tools.benchmark_graph_isomorphism --matching-lift 2 1 --compare-refinement
python -B -m np.tools.benchmark_graph_isomorphism --matching-lift 3 1 --matching-lift 1 100
```

### The quotient can retain general graph isomorphism

For $t\ge 2$, replace each vertex of an arbitrary undirected graph $G$ with $t$ independent clones, and replace each edge by the full bipartite block between the two clone sets. Take two copies of the expanded graph and match corresponding vertices. Attach a hub to every vertex in each layer, link the hubs, and attach a pendant path of length one to the first hub and a pendant path of length two to the second. For $n>0$ this gives $2tn+5$ vertices and $2t^2m+3tn+4$ edges. The empty graph maps to a singleton.

The hubs have degree $tn+2$, above every other degree. Only the first hub has a leaf as a direct neighbor, so color refinement identifies the two layers. The matching between the layers forces both copies to use the same permutation. Each layer's stable colors are unions of whole clone sets, since clone permutations are automorphisms acting simultaneously on both layers. Neighbor counts within a layer are multiples of $t$. Thus every nonsingleton vertex belongs to a two-vertex matching component and the only choices between these components come from the original expanded graph.

An isomorphism of the original graphs extends to the two-layer construction. Conversely a map of the construction induces a layer isomorphism and hence a map of the quotient by equal open neighborhoods, with the original class sizes obtained by dividing the expanded sizes by $t$. Equal-open-neighborhood classes are independent and have uniform adjacency between classes, so their sizes suffice to lift a quotient map to the original graph. For exact counts, each class $C$ contributes the recoverable factor $(t|C|)!/|C|!$. Multiplying over the classes gives the total divisor. This is a linear-size reduction for fixed $t$, so GI restricted to the two-vertex matching components here is as hard as general GI. [Construction and divisor](testing/graph_isomorphism.py)

The example also gives a limit on forcing images from a bounded number of anchors. If at most $q$ vertices are fixed, choose $t\ge q+2$. In each original clone set at least two indices remain unmarked. Swapping any two unmarked indices simultaneously in both layers preserves the graph and every anchor. Consequently every unmarked clone still moves under the anchor stabilizer. Any isomorphism-invariant single-valued selection from the anchors must be fixed by that stabilizer, so repeated such selections can name only the fixed markers, the marked clones and their mates. The remaining work concerns relationships among the components, even when their local symmetries are known explicitly.

This gives two different outcomes for the polynomial-time attempt. Uniform cross-component blocks allow all local choices to be combined by exact multiplication. Arbitrary cross-component blocks retain the original isomorphism problem even when each component has size two. The reduction identifies where a general algorithm needs stronger structure than deterministic propagation. [Inherited-decomposition preprint](https://arxiv.org/html/2611.01399v2)

### Polynomial counting on forests of coupled matching components

The matching finish now retains mixed adjacency between matching components. It first checks the totals of all ordered cross-component color blocks. Complete blocks depend only on the colors and can be set aside. The remaining nonempty blocks give a coupling graph, with one vertex per matching component and one edge per pair of components sharing a mixed block. The finish closes the node when this graph is a forest. The two directions of every interface remain in its code. [Matching extraction](isomorphism_matchings.py), [Forest algorithm](isomorphism_forests.py)

Each matching component of size $s$ has at most $s$ candidate vertex orders, one for each possible root of its least frequent color, with ties broken by the shared color labels. A tree message is conditional on the order of its parent component. For each candidate order of the current component, the message records its rooted internal code, the exact interface in the two orders, and the sorted codes of its children conditional on its own order. The least message code represents the subtree conditional on its parent order. These codes use a shared label table for the two inputs.

The count for a candidate order multiplies the child counts and the factorial of each multiplicity of identical child messages. Distinct orders attaining the same least code contribute disjoint maps, so their counts add. For an unrooted tree use its center or both candidate centers and sum over the centers attaining the chosen code. Equal tree types in the forest contribute their usual factorial matching factor. This is an induction on subtrees. An equality of message codes permits precisely the internal maps, interface-preserving maps and identical-child permutations included in the count. The stored orders reconstruct one such map.

For a parent and child of sizes $p$ and $s$, there are at most $ps$ pairs of orders to consider. Each child has one computed message for each of its parent's orders, and descendant work is reused when evaluating different ancestors. Summing the sizes of the order products over edges is polynomial in the original vertex count. This gives a polynomial-time exact solver on the forest promise, including unbounded matching components and nonabelian internal groups. The width condition here applies to the coupling graph. [Related bounded-treewidth canonization](https://arxiv.org/abs/1404.0818)

The benchmark couples uncolored $S_3$ matching components along a path. Each interface connects permutations of equal parity by two complete bipartite blocks. One common parity and three translations of that parity per component give $2\cdot 3^k$ internal choices. Path reflection doubles that count. The negative fixture replaces one interface by a connected, 3-regular bipartite graph with the same degrees.

| Components | Vertices | Exact count | Refinement nodes | Forest nodes |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 66 | 36 | 49 | 1 |
| 3 | 96 | 108 | 151 | 1 |
| 3, changed interface | 96 | 0 | 7 | 1 |
| 64 | 1,926 | $4\cdot 3^{64}$ | Skipped | 1 |
| 100 | 3,006 | $4\cdot 3^{100}$ | Skipped | 1 |
| 100, changed interface | 3,006 | 0 | Skipped | 1 |

The 100-component positive and negative cases took about 0.52 s and 1.76 s respectively in this run. The tests also check relabelings, a directed star with interchangeable children and multiple identical trees with their forest multiplicities.

```powershell
python -B -m np.tools.benchmark_graph_isomorphism --matching-path 2 3 --compare-refinement
python -B -m np.tools.benchmark_graph_isomorphism --matching-path 16 64 100
```

### A bounded cut to a forest

The forest theorem extends to a coupling graph with a feedback vertex set of at most $k$ components. For fixed $k$, find one such set in the source by enumerating subsets of size at most $k$. Fix an anchor in each selected component and enumerate its possible image vertices in the target. There are at most $N^k$ joint choices for $N$ total vertices. Each anchor image determines its entire matching-component map. Reject collisions, invalid internal maps and inconsistent adjacency among fixed vertices. Delete the selected components and the corresponding image components. Record each remaining vertex's exact incidence to the fixed vertices as additional labels, keeping the original matching transitions. The remaining problem is a forest on both sides for any valid map. Sum the forest counts over the disjoint anchor choices. This gives polynomial time for every fixed $k$.

An in-memory prototype used the forest routine to cut one component of an uncolored 126-vertex cycle of four $S_3$ components. It counted 1,296 maps over 24 anchor choices. Reversing the parity relation on one interface gave zero over the same 24 choices. Each altered interface is individually isomorphic to the original. The single reversed parity around the cycle causes the global obstruction. The main solver currently implements the forest case.

### A bipartite, 2-degenerate quotient still captures general GI

For each edge of an arbitrary simple undirected graph $G$, replace the edge by two new degree-two vertices, each adjacent to the original endpoints. Add three private leaves at each original vertex. Call the result $J(G)$. Its original vertices have degree at least three, its edge vertices have degree two, and its private leaves have degree one. Thus $J(G)\cong J(H)$ exactly when $G\cong H$. Each original isomorphism allows two permutations of each pair of edge vertices and six permutations of each triple of leaves, giving the exact factor $2^m6^n$.

Take two copies of $J(G)$, match corresponding vertices across them, and attach the two distinguished hubs and pendant paths from the earlier construction. The hubs identify the layers and the cross-layer matching forces the same map in both copies. In each layer the intermediate pairs and leaf triples stay together under refinement, since their permutations extend to automorphisms of the double. Every intra-layer edge meets one of these groups. The original endpoint has at least two neighbors of that group's color, so the block is never a reversible matching. Consequently every unsettled matching component has exactly two vertices, one from each layer. For $n>0$ the output has $8n+4m+5$ vertices and $18n+14m+4$ edges, with divisor $2^m6^n$. The construction handles $n=0$ with a singleton.

After contracting the matching pairs, the coupling graph is a subgraph of $J(G)$ because the construction can only discard complete cross-component blocks. It is bipartite and 2-degenerate. Delete the private leaves and edge vertices of degree at most two, then the isolated original vertices, to see the degeneracy bound. Thus a polynomial algorithm for every 2-degenerate coupling graph of this form would decide general graph isomorphism. For coupling-graph degeneracy alone, the first step beyond forests already captures the general problem. [Construction](testing/graph_isomorphism.py), [Tests](tests/test_graph_isomorphism.py)

The direct audit of the general bound gives a polynomial solvable-cover reduction, a small-anchor terminal, and exponential obstructions for exact point and single-field vector encodings. [Proof audit](research/gi_polynomial_bound.md)
