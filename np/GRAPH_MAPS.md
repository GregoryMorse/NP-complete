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
