# Graph deletion: exact witnesses, constructions and native counting

Ranks 44-47 share a [relation](families/deletions.py), [obstruction search](families/deletion_search.py), [checked graph views](families/deletion_views.py) and [functional SAT compiler](encodings/deletion_cnf.py). They add four nodes to the family atlas. The 899-record objective remains active.

The [optional packing step](research/deletion_choices/README.md)
replaces unused-variable gadgets after 3SAT normalization. A single
square gives a parsimonious encoding of two free bits for Feedback
Vertex Set. The same choice count for Odd Cycle Transversal uses a
path shared by two odd cycles. The [proof](research/deletion_choices/Incidence.lean)
allows arbitrary detached components with one deletion per component.
The older positive-width results below keep the whole conflict graph fixed.

## Relations and boundary conventions

| ID | Residual predicate | Deletion slots |
|---|---|---|
| `feedback-vertex-set` | Undirected forest | Vertices |
| `directed-feedback-vertex-set` | Directed acyclic graph | Vertices |
| `directed-feedback-arc-set` | Directed acyclic graph | Input arcs in canonical graph order |
| `odd-cycle-transversal` | Undirected bipartite graph | Vertices |

Inputs are simple, loop-free labeled graphs with an explicit direction flag and a signed integer bound k. Directed two-cycles are allowed. Every witness is a full Boolean deletion vector D with |D| <= k. Redundant deletions count; minimum and inclusion-minimal solutions are separate problems. Vertex/arc counts, k and its signed width, vertex and slot ID widths, endpoint payload and witness width are recorded. A graph has endpoint payload 2m max(1, bit_length(n_v-1)); headers and the explicit vertex universe are additional input data. Threshold payload is `b_k`. For arc deletion the slot count is m_a; otherwise it is n_v.

Negative k is a valid NO instance, including an empty graph. At k=0 only the all-false vector is possible. Acyclic/bipartite graphs retain all bounded deletion choices; for s independent slots the count is sum(binomial(s,j), 0 <= j <= min(s,k)). Deleting every slot is permitted when k >= s. Direction mismatches, Boolean bounds, self-loops, invalid endpoints and malformed vectors are rejected. There is no silent quotient or auxiliary freezing.

## Direct incoming constructions

### Vertex Cover to Directed Feedback Vertex Set

`GD01`: raw vertex cover to directed feedback vertex set replaces each undirected edge by both arcs. Parameters are n_v'=n_v, m_a'=2m_e, k'=k. A remaining edge is a directed two-cycle; absence of all remaining edges is equivalent to acyclicity. The same vertex vector is the witness in both domains, for every signed bound. This observation also appears in the primary solver source [P87, SEA 2023](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SEA.2023.10). Its complete optimization solver has additional reductions whose counting behavior is a separate obligation. No upstream code was copied.

With the same vertex labels and agreement on every deletion mask, any loopless
directed target must emit both orientations of each source edge. Delete all
vertices except an edge's endpoints. The residual directed graph must contain
a cycle, and on two loopless vertices the only possible cycle uses both arcs.
This proves the attained arc minimum `2*m_e` in the stated class. Lean also
checks the exact witness maps, the graph dimensions and the unchanged signed
bound. The 67 direct and 17 composed replay profiles compare complete witness
sets, labeled graph outputs and integer widths. The compositions start from
Independent Set, Clique and Set Packing.
[Proof](research/graph_deletion/CoverToDirectedDeletion.lean) ·
[Replay](results/graph-deletion-cover-to-directed-lean.json).

### 3-CNF to deletion problems

`GD02`: <=3-CNF to each deletion domain emits its gadgets directly from a shared local-tuple layout. It does not call another public reduction or a solver. Normalize clauses by removing tautologies, repeated literals and duplicate clauses, retaining all declared variables. Let u,b,t count the remaining clauses of widths 1,2,3. An empty clause emits the zero-vertex target with k=-1. Otherwise define

    N = 2n + u + 3b + 7t
    M = n + u + 9b + 42t
    K = n + 2b + 6t
    A = number of declared variables absent from every normalized clause.

The base graph has a two-vertex choice clique per Boolean variable and a clique of allowed truth rows per clause. Row-to-variable edges forbid incompatible choices. These disjoint cliques certify that any independent set has size at most n+u+b+t, so any cover has size at least K. A satisfying assignment selects exactly one vertex in each clique, uniquely. Its complement is a cover of size K, with an explicit inverse.

| Destination | Exact n_v' | Exact edge/arc count | k' |
|---|---:|---:|---:|
| Directed feedback vertex set | N | 2M arcs | K |
| Undirected feedback vertex set | N+M+A | 3M+2A edges | K |
| Odd-cycle transversal | N+M+A | 3M+2A edges | K |
| Directed feedback arc set | 2N+2A | N+2M+4A arcs | K |

For FVS and OCT, retain each base edge and add one private triangle vertex. Add a second only when the edge is an isolated variable pair. For directed FAS, use in-ports, out-ports and one direct connector per direction of a base edge. Only isolated variable pairs get a second connector path, using one private vertex in each direction. The clique certificate forces an accepted target deletion to spend its entire budget on the core. Both witness maps use the ordinary core deletion mask, located at the designated internal arcs for FAS. [Registered constructors](transforms/deletions.py) · [Shared emitter](encodings/deletion_layout.py)

These formulas determine all integer and ID widths. The former uniform constructors used `r=K+1` copies, with dimensions `N+rM,(2r+1)M` for an undirected fan and `2N+2rM,N+4rM` for directed FAS. Lean proves that the new layout uses at most as many vertices and edges or arcs on every live input. Both layouts use the same signed empty-clause branch. The registered layout strictly improves 1,552 of the 3,124 incoming replay profiles. [Formula ledger](REDUCTION_FORMULAS.md) · [Lean comparison](research/graph_deletion/DeletionSatIsolation.lean) · [Recorded comparisons](results/graph-deletion-tight-cover.log)

## Smaller bundles under a tight cover bound

Let `S` be the deleted core vertices, or the vertices whose designated port arcs were deleted. Let `U` be the base edges with both endpoints outside `S`. Adding one endpoint per edge of `U` gives a cover of size at most `|S|+|U|`. For the SAT layout every base cover has size at least `K`. If a target deletion pays two private slots per uncovered edge, it also satisfies `|S|+2|U| ≤ K`. Together the inequalities force `U` to be empty, `|S|=K` and every auxiliary deletion bit false.

For FVS and OCT, each uncovered base edge and each undeleted satellite form a triangle. Two satellites charge two distinct slots. If the retained core has no base edge, each surviving satellite has at most one neighbor and the residual graph is a union of stars and isolated vertices. For directed arc deletion, use one direct connector and one private length-two connector in each direction. When both designated arcs survive, any surviving connector in each direction completes a directed cycle. Blocking it requires cutting both connectors in at least one direction. Connector arc sets are disjoint across base edges. A base cover leaves no surviving connector with a designated arc on both ends, so it breaks every directed cycle.

| Layout at positive `K` | Vertices | Edges or arcs |
|---|---:|---:|
| Exact FVS or OCT | `N+2M` | `5M` |
| Decision FVS or OCT | `N+M` | `3M` |
| Exact directed FAS | `2N+2M` | `N+6M` |
| Decision directed FAS | `2N` | `N+2M` |

All four layouts retain the threshold `K`. The exact `K=0` branch uses the one-copy formula. Negative thresholds emit the empty graph at threshold `−1`. The directed FVS layout uses the same bidirected base graph in both contracts. The graph label and endpoint payload formulas in the relation apply to the displayed sizes. Exact maps retain the ordinary core deletion mask and put zeros in every auxiliary slot. For directed FAS the designated arc slots are looked up in canonical arc order.

One copy charges one slot per uncovered edge, enough to repair a decision witness within the given budget. Zero copies fail even for decision on two disjoint edges with budget one. The source needs two deletions, while the residual base forest or connector-free port graph already passes. For a four-vertex path at budget two the source has three covers. The one-copy targets have five FVS or OCT deletions and seven directed FAS deletions. Neither count is divisible by three. Two copies attain the positive-budget exact minimum in the uniform disjoint-bundle class with the base graph and core mask retained. For simple directed connectors with private internal vertices in each direction, the shortest pair of arc-disjoint paths is one direct arc and one length-two path. This attains one added vertex and three connector arcs per direction. These are bounds within the stated template classes.

The prototype replay checks both complete target inventories on 1,060 graph and budget profiles, covering 47,332 eligible words. On the incoming 3-CNF suite it matches 4,660 inverse pairs and shrinks 1,546 of 3,124 graph outputs. Lean checks the shared cover repair, disjoint-slot charge and exact budget conclusions. [Constructor](research/graph_deletion/tight_cover.py) · [Replay](results/graph-deletion-tight-cover.log) · [Lean budget audit](results/graph-deletion-tight-budget-lean.json)

The typed undirected fan uses a separate private vertex for each edge and copy index. Lean checks that its emitted edge list has the stated adjacency and size formulas. A retained triangle forces a private deletion for each copy of an uncovered edge. A covered core leaves a forest and admits a two-coloring. These facts prove one-copy decision equivalence and the exact witness inverses at a tight cover bound with two or more copies per edge. Lean also checks a zero-copy false positive for decision and a one-copy extra witness outside the retained-core exact map. The cross-language replay compares labeled vertices, edges and all 193 core-word extensions on nine layouts. [Fan proof](research/graph_deletion/DeletionFan.lean) · [Fan audit](results/graph-deletion-fan-lean.json)

For directed FAS, Lean constructs a topological ranking from a covered core. For an uncovered edge, surviving connectors in both directions complete a directed cycle. Breaking it requires a distinct cut on each path in one direction. The proof gives decision equivalence with at least one connector per direction and exact witness inverses at a tight cover bound with at least two, or at bound zero with at least one. With `D=Σ_e (r_e−1)` private detours per direction counted across the base edges, the emitted graph has `2N+2D` vertices and `N+2M+4D` arcs. A separate Python replay checks nine directed layouts, including 193 raw core-word extensions in canonical arc order. [Port proof](research/graph_deletion/DeletionPorts.lean) · [Port and tag audit](results/graph-deletion-ports-lean.json)

The native cover recognizer checks the smaller layouts directly from their adjacency. It accepts a direct connector or a private length-two path after verifying the port and endpoint roles. Bundles that exceed the budget still certify coverage by themselves. With two private charges per uncovered edge, the recognizer checks a clique partition with a cover lower bound at least the budget. This guard lets the solver and the reverse CNF compiler use the same exact cover view for the compact layouts. The replay checks 2,072 positive-budget SAT outputs through the native counter and reverse 3-CNF codec, preserving ordinary witnesses and the original variable count. It checks 696 one-edge perturbations and keeps all witnesses in the three slack-budget controls. [Checked view](families/deletion_views.py) · [Replay](results/graph-deletion-tight-cover.log)

### One-copy SAT layout

The local-tuple SAT compiler has `q` clique blocks and `K=N−q`. Let `t_i` be the number of core vertices kept in block `i`. Even one copy per edge requires at least `choose(t_i,2)` auxiliary deletions within that block. The remaining budget is `Σ_i (t_i−1)`. Since `choose(t,2)+1≥t`, any feasible target must keep one or two vertices per block and leave no cross-block edge uncovered. Any additional charge from a doubled internal edge is also impossible.

Two kept rows in a clause block differ on a declared scope variable. Their combined conflict neighborhood contains both choices of that variable, and at least one choice is kept. Similarly, keeping both choices of a used variable conflicts with every row in any incident clause block. Thus two kept vertices can occur only in an unused-variable pair. Doubling those isolated edges forces exactly one retained vertex in every block, with no auxiliary deletions. A satisfiable input with an unused variable needs two copies on that isolated pair in this template class. One copy allows a private deletion in place of either Boolean choice.

Let `A` be the number of variables unused after clause normalization. The resulting exact FVS and OCT maps have `N+M+A` vertices and `3M+2A` edges. Exact directed FAS has `2N+2A` vertices and `N+2M+4A` arcs. These attain the per-edge minima in the fixed local-tuple class with at least one connector per edge or direction and a choice of one or two copies. The thinner prototype improves 1,542 outputs over the two-copy prototype and has complete target inventories on 163 profiles. [Compiler](research/graph_deletion/tight_cover.py) · [Replay](results/graph-deletion-thin-views.log)

The native recognizer uses a clique partition of the candidate base. For each one-copy internal edge it checks that the combined neighbors of its endpoints contain an entire other block. The fan parser considers interchangeable leaf and satellite labels. The directed parser recovers a pendant pair from a three-arc detour returning to its parent in-port. Both check the resulting decomposition against the actual graph. The solver and reverse 3-CNF codec pass on all 2,072 positive-budget incoming profiles for the thinner layout. [Checked view](families/deletion_views.py)

Lean proves that this per-edge certificate gives exact ordinary witness bijections for all three typed graph constructions at budget `N−q`, where `q` is the number of clique blocks. If two uncovered edges shared an endpoint, selecting it would repair both with one deletion and yield a cover below the clique bound. Thus the uncovered edges must be disjoint. Repairing an uncovered cross-block edge at one endpoint would empty its block. Repairing an uncovered protected internal edge would require a second uncovered edge incident to one of its endpoints. Every remaining uncovered edge would have to be internal and use one copy, so the certificate rules out all of them. For one- and two-copy layouts Lean derives the displayed size formulas with the number of doubled edges in place of `A`. [Shared budget proof](research/graph_deletion/DeletionCliqueBudget.lean) · [Checker, size laws and codecs](research/graph_deletion/DeletionCliqueAdapters.lean)

The executable Lean checker and codecs agree with 18 complete Python target inventories from six CNFs, including a free variable, contradictory units and a binary clause. The isolated one-copy control is rejected by the certificate checker. It gives three models for each undirected deletion target and four for directed FAS, while the exact layouts have two each. This is a scoped counterexample to one-copy exactness, and it illustrates when the factor-two directed version can save space. [Clique audit](results/graph-deletion-cliques-lean.json)

Lean verifies the SAT constructor's certificate for every live normalized input. A differing column gives a protecting variable block for two distinct clause rows. An incident clause gives a protecting block for the two choices of a used variable. The graph's isolated edges are in bijection with the variables absent from the normalized clauses, so the number of doubled bundles is exactly `A`. Lean composes normalization and the ordinary SAT witness codec with each graph adapter and proves the displayed sizes. For an empty clause it verifies the empty target with threshold `−1`. [Certificate proof](research/graph_deletion/DeletionTupleGraph.lean) · [SAT witness proofs](research/graph_deletion/DeletionSatSource.lean) · [Isolation and size proofs](research/graph_deletion/DeletionSatIsolation.lean)

The end-to-end audit compares 33 labeled targets, 27 complete target witness sets and 66 witness round trips with the registered Python reductions. The cases include no clauses, an empty clause, duplicate and tautological clauses, and the formula with all eight ternary clauses. The same audit checks the factor-one witness compositions of the 51 registered routes whose other stages have typed proofs. Remaining typed route chains are tracked separately. [SAT source audit](results/graph-deletion-sat-source-lean.json)

Lean separately verifies the one-copy decision construction from 3-SAT and proves its simultaneous vertex and edge minima within the fixed-base fan and direct-port classes that require a positive bundle on each edge or direction. The replay compares 33 labeled decision targets and enumerates 27 complete inventories. For the isolated-variable control, the exact targets each have two witnesses. The smaller one-copy targets have three for FVS, three for OCT and four for directed FAS. [Decision proof](research/graph_deletion/DeletionSatDecision.lean) · [SAT source audit](results/graph-deletion-sat-source-lean.json)

### Division for directed feedback arc set

An unused-variable port pair with only direct connectors forms an isolated directed four-cycle. At the tight budget, the other blocks still force one retained core vertex each. In an unused-variable component exactly one arc must be deleted. Its four choices encode the Boolean value and one independent tag. Deleting a designated arc gives tag zero. Deleting the outgoing connector for the same base vertex gives tag one. The inverse reads the endpoint and the arc type in canonical arc order.

Removing all `A` unused-variable detours gives `2N` vertices and `N+2M` arcs with the same budget `K`. This saves `2A` vertices and `4A` arcs relative to the registered exact layout. The one-copy decision size bound also applies to this division layout within the fixed-base positive-connector class. The FVS and OCT one-copy component has three choices where the source has two, so it lacks a positive integer divisor in this template. [Tagged codec](encodings/deletion_layout.py) · [Size bound](research/graph_deletion/DeletionSatDecision.lean)

Lean proves that every connector cut at the tight budget belongs to an uncovered marked pair, with exactly one connector cut on that pair. Swapping each such cut with the designated arc preserves the budget and restores an exact core cover. The inverse reinstates the recorded cuts and proves the resulting graph is acyclic. This gives a bijection between complete ordinary target masks and SAT assignments paired with `A` independent bits, in normalized unused-variable order. The count is exactly `2^A` times the source count. The empty-clause branch gives an empty graph at budget `−1` with divisor one. The registered count-recovery variant is GD02F-directed-feedback-arc-set. It uses the shared tagged codec and the same exact parameter evaluator as the exact variant. Keep the compact variant for live instances with A>0, where it strictly shrinks both graph coordinates. When A=0 or an empty clause compacts the input, the two layouts coincide. [Cut inventory](research/graph_deletion/DeletionPortInventory.lean) · [Product proof](research/graph_deletion/DeletionPortProduct.lean) · [SAT count law and exact recovery](research/graph_deletion/DeletionSatDivision.lean)

The Lean replay checks eight complete Python target inventories and 104 tagged round trips. The cases include three unused variables, interleaved used and unused variables, contradictory units with an unused variable, and an empty clause. Four satisfiable cases give a strict size saving and a divisor greater than one. The wider prototype replay checks 1,299 ordinary lifts over 519 inputs, including 24 complete target inventories. [Production Lean replay](results/graph-deletion-arc-division-production.json) · [Prototype replay](results/graph-deletion-thin-views.log)

### Exact minimum for directed ports

Fix the local-tuple base graph, the tight budget `K`, and the port construction with a direct connector and the same number of private length-two detours in each direction for every base edge. The detour count may vary arbitrarily between edges. Let `J` be the sum of these counts over base edges, counted once per edge. The target vector is `(2N+2J, N+2M+4J, K)`. Let `B` count the unused-variable pairs with zero detours. Lean proves that the count is exactly `2^B` times the source count, even when other pairs or edges have detours. Each tag is local to a thin isolated pair. Every detour survives in every feasible mask. [Witness factorization and size proof](research/graph_deletion/DeletionSatPortOptimum.lean) · [Cut inventory](research/graph_deletion/DeletionPortInventory.lean)

For a satisfiable input, exact counting requires at least one detour per direction on each unused-variable pair. A single thin pair supplies two target witnesses for every source witness, so no exact-count bijection exists for that candidate. The registered `J=A` layout therefore minimizes both vertices and arcs in this fixed-base class. One-copy decision and division use `J=0`, which minimizes both coordinates among positive connector widths. The exact lower bound uses a positive source count. Zero-count inputs can have exact count zero for smaller layouts as well. [Shared lower bound](research/graph_deletion/DeletionPortLayout.lean) · [SAT instance](research/graph_deletion/DeletionSatPortOptimum.lean)

The mixed-width comparison checks eight complete target inventories against Python, eight exact reference inventories and 46 tagged round trips. Two free variables give 4 exact masks, 8 masks with either one of the two pairs thinned, and 16 with both thinned. Doubling a protected edge gives the same count at a larger size. Reproduce with `python -m np.research.graph_deletion.verify_fan --port-optimum`.

### Exact minima for undirected fans

Fix the same base graph and budget and give each edge a positive number of satellites. If `W` is their total count, the shared feedback vertex set and odd cycle transversal layout has vector `(N+W, M+2W, K)`. On a satisfiable input, an unused-variable pair with only one satellite admits an additional witness. Keep both endpoints and cut the satellite in place of the chosen endpoint. The remaining component is a single edge. Lean proves that this move keeps the same budget and is valid in both deletion domains. It also proves that every ordinary cover still gives a distinct witness and the additional mask lies outside that image. Exact counting therefore requires at least two satellites on each unused-variable pair. The registered layout has `W=M+A` and attains both coordinate minima in this class. The decision layout attains `W=M`. [Shared splice proof](research/graph_deletion/DeletionFanSingle.lean) · [Lower bound](research/graph_deletion/DeletionSatFanOptimum.lean)

Lean also classifies the auxiliary deletions of every feasible mask in the class. Each deleted satellite belongs to an uncovered marked pair. Every thin unused-variable component has exactly one local cut among its two endpoints and the satellite, even with other thin components present. The complete Python census checks 16 mixed target inventories, 16 exact reference inventories, 44 ordinary masks and 40 extra masks. For two unused variables the mixed counts are 4, 6, and 9 as zero, one, or two pairs are thinned. Reproduce with `python -m np.research.graph_deletion.verify_fan --fan-optimum`. [Cut inventory](research/graph_deletion/DeletionFanInventory.lean)

Let `B` count the thin unused-variable pairs, `S` the SAT models, and `T` the target deletion masks. Lean constructs a bijection between target masks with `B` binary tags and SAT models with `B` ternary tags. It proves that exchanging the local choices preserves both the budget and the outside mask, with forest and bipartite validity checked separately. The law `T × 2^B = S × 3^B` gives exact recovery by multiplying `T` by `2^B` and dividing by `3^B`. If `S>0` and `B>0`, the reduced ratio has a nontrivial even denominator, so no integer fiber divisor exists. The result covers every positive width schedule on the fixed base of a live normalized input, including a zero model count. The signed empty-clause branch uses the earlier empty target. [Witness product](research/graph_deletion/DeletionFanProduct.lean) · [SAT count law and recovery](research/graph_deletion/DeletionSatFanCounts.lean)

The count replay checks both inverse maps over 156 tagged words, with 16 complete mixed inventories and 16 complete exact references. The comparison independently checks the canonical slot order, all binary and ternary codes, and exact divisibility after scaling. Reproduce with `python -m np.research.graph_deletion.verify_fan --fan-counts`. [Count audit](results/graph-deletion-fan-counts-lean.json)

## Registered one-copy undirected fans

The decision variants GD02D-feedback-vertex-set and GD02D-odd-cycle-transversal use one private satellite per base edge. On live inputs their parameter vector is (N+M, 3M, K). The exact variants use (N+M+A, 3M+2A, K), so the decision layout saves A vertices and 2A edges when A>0. The size minima apply to the fixed base with positive private fan widths. The empty-clause branch emits the empty graph at budget ?1.

To decode a feasible deletion mask, select the first endpoint of each base edge uncovered by its core mask. The budget proof charges one satellite to each such edge and the clique partition forces the repaired cover to be tight. Lean checks the signed encoder and decoder, including decode after encode. For live sources with S source witnesses and T target witnesses, T?2^A = S?3^A. Multiply T by 2^A and divide by 3^A to recover S. General fibers are unequal and the positive cases with A>0 have no integer uniform divisor. The registry uses its decision contract for these two variants. Both emit 27 target witnesses on the eight-witness strict fixture. [Typed codec](research/graph_deletion/DeletionSatFanDecision.lean) ? [Count fixtures](results/counting_examples.json).

The isolated replay compares 16 complete small target inventories and 56 Lean core repairs. The Python encoder and decoder round-trip all 32 source witnesses. [Focused replay](results/graph-deletion-fan-decision-lean.json).

## Reverse encodings and structural elimination

`GD03` provides CNF and <=3-CNF outputs with cycle/reachability graph recipes and binary/unary/direct/auto cardinality recipes. Every internal gate has its full truth definition, so each accepted source vector extends uniquely. Encoders and decoders check both inverse laws on witnesses.

Constant cases eliminate every input bit when there is at most one possible source witness. Otherwise all raw deletion bits survive unless a checked structural proof makes them determined.

The graph-only cover recognizer checks bidirected graphs, triangle-fan graphs and port/path graphs, including their bundle sizes. It does not rely on construction metadata. For a recognized base graph, form a verified clique partition with q blocks. At most q vertices can be kept, so at least N-q original deletions are necessary. If this exceeds k, emit false. If equality holds, every clique must keep exactly one vertex and all optional deletion slots must be false. Encode base cover edges and one negative deletion clause per clique; no global cardinality network is needed. The raw size is n=N, m=M+q, L=2M+N. Unique prefix-OR splitting adds S=sum(max(block_size-3,0)) variables, 3S clauses and 6S occurrences for <=3-CNF.

The runtime checks the reconstructed labeled graph and validates the clique partition before it uses the cover bound. Lean certifies the raw witness bijections for accepted fan and port certificates, including optional deletion slots, and for accepted bidirected graphs. The focused replay checks 366 profiles, with 70 complete raw witness inventories and 48 explicit label or arc round trips. [Lean checks](research/graph_deletion/DeletionProductionViews.lean) · [Verification receipt](results/graph-deletion-graph-views-lean.json)

For positive tight budgets, a shared Lean dispatcher proves the exact raw witness and count laws through both CNF widths. It chooses the functional table when the table certificate passes and the block clauses otherwise. Replay compared all signed clauses and full witness inventories on 26 raw profiles across the four deletion kinds, testing all 416 registered recipe profiles. For port cases the replay supplies the internal arc labels selected by Python, and Lean checks the entire labeled shape. [Lean dispatcher](research/graph_deletion/DeletionCoverDispatch.lean) · [Dispatch audit](results/graph-deletion-cover-dispatch-lean.json)

For checked graph-only cover views with slack, the Lean compiler retains every raw deletion slot. It composes the direct, unary or binary budget codec with the positive cover clauses. SAT and 3SAT can use different effective recipes. An already narrow tape keeps its witness codec, while wider clauses get unique prefix extensions. The audit takes effective recipe choices from Python and compares the full signed tapes with the typed compiler. It passed nine raw profiles, 144 registered recipe combinations, 52 complete target inventories and 1,056 exact witness round trips. It includes a width-dependent automatic choice, the direct-enumeration cutoff and a 128-bit budget. Arbitrary-input refinement of the Python cover-view discovery and recipe scoring remains open. [Slack witness compiler](research/graph_deletion/DeletionSlackCNF.lean) · [Slack replay](results/graph-deletion-slack-cnf-lean.json)

If the raw mask has $s$ slots and the budget is at least $s$, the cover tape uses $s$ variables, $E$ clauses and $2E$ literal occurrences for $E$ distinct base edges. Its maximum width is two for $E>0$ and zero otherwise. For injective slot labels and distinct ordered base edges, the Lean lower bound matches clause count, occurrences and width simultaneously among CNFs on those same mask coordinates with pointwise identical acceptance. [Fixed-coordinate optimum](research/graph_deletion/DeletionSlackOptimum.lean)

The constant SAT and 3SAT outputs have exact witness maps. Negative budgets and positive budgets below a checked clique floor produce one empty clause. A feasible empty mask at zero budget, or feasible empty slots, produces the empty formula. The two outputs attain $(0,1,0,0)$ and $(0,0,0,0)$ in variable, clause, literal and width order. Every contradictory CNF needs at least one clause. The zero-budget proof takes a reflected graph verdict. Replay checks that verdict against the independent graph oracle and checks all four certified below-floor adapters. It passed 25 raw profiles, 50 typed targets and 600 option requests including automatic modes. [Lean constant compiler and bounds](research/graph_deletion/DeletionConstantCNF.lean) · [Constant replay](results/graph-deletion-constant-cnf-lean.json)

An additional [functional table check](families/cover_tables.py) can eliminate the local rows themselves. Two-vertex clique classes represent Boolean choices; distinct pairs must have no cross edges. Each other clique must connect only to those pairs and its own rows. Every row must have exactly one neighbor in each pair in a common scope of size at most three. Compatible input patterns must be distinct. These checks certify a unique row for each allowed input pattern. Emit one clause for each forbidden pattern and reconstruct the unique selected row in the decoder. If there are v pairs and table scopes a_i with h_i distinct rows, then

    n' = v
    m' = sum(2^a_i - h_i)
    L' = sum(a_i * (2^a_i - h_i)).

All clauses already have width at most three. Ambiguous rows, cross-table edges or failed checks use the full exact encoding. This recognizes the local-tuple construction without knowing its source: a three-variable single-clause instance returns to three variables and one clause in all four domains. One hundred free Boolean variables return to 100 SAT variables and no clauses, preserving 2^100 witnesses.

With slack bounds, auxiliary choices remain raw witnesses. A two-vertex edge at cover budget 2 has three covers. Its triangle fan has nine deletion witnesses, with fibers 1,4,4; the port construction has 27, with fibers 1,13,13. These unequal fibers cannot be recovered by a single uniform division. They are counterexample fixtures, not admitted raw-VC bijections. Reverse compilers keep these choices and reproduce all nine or 27 witnesses.

## General graph and bound encodings

Complete simple-cycle enumeration emits positive deletion clauses for every minimal obstruction: directed/undirected cycles, or odd cycles for OCT. Every examined DFS edge counts toward the work limit max(64,4(n_v+m+1)^2). Incomplete enumeration is discarded and replaced by functional reachability; it never emits an incomplete obstruction set. This guard bounds preprocessing work even on dense graphs with exponentially many cycles.

Directed reachability uses positive-length Warshall closure and forbids each reachable diagonal. Forest verification inserts retained edges in a fixed order and forbids insertion between already-connected endpoints. Bipartiteness uses the parity double graph and forbids connectivity from (v,0) to (v,1). These verifiers give polynomial circuits on arbitrary inputs.

Cardinality choices use balanced binary sums, fully defined prefix threshold values, or direct forbidden-subset clauses. Direct mode is used only when binomial(s,k+1) <= max(1,s^2); otherwise it falls back to a polynomial network. Signed/repeated literals are tested independently. Auto cardinality compares standalone gate recipes with a fixed false bit; it need not minimize the entire context-specific output. `deletion_cnf_frontier` instead constructs and removes actual componentwise dominance in (n,m,L,k), deduplicating identical instances. Crossing forms remain. This finite recipe frontier is not a literature-wide optimum certificate.

The typed nonconstant dispatcher applies after constant and cover-view checks on a normalized, loopless, simple graph. It composes the existing codecs for budget-only formulas, completed cycle clauses and reachability circuits with one raw deletion witness type. A certified no-cut verdict selects the budget-only formula. Exhausted cycle search selects reachability. Lean proves SAT witness bijections and carries the width bound into the 3SAT target type. [Dispatcher proof](research/graph_deletion/DeletionFallbackCNF.lean)

The fallback budget selector uses a Pascal row with `O(s(k+1))` additions for active `k < s`. Lean identifies its cutoff with the exact binomial coefficient and proves the least lexicographic `(L,n,m,k)` score among eligible standalone tapes, including the case where a direct request exceeds the cutoff. The automatic graph selector compares the two complete tapes at the chosen width and effective budget when cycle search completes, with ties going to cycles. Reachability is the sole eligible graph encoding after exhaustion. The minima concern these recipe classes and this score order. [Budget selection proof](research/graph_deletion/DeletionBudgetSelection.lean) · [Graph selection proof](research/graph_deletion/DeletionFallbackSelector.lean)

A directed feedback arc-set fixture with seven vertices, 30 arcs and deletion bound two separates the widths. At the effective budget recipe selected by a direct request, the SAT cycle tape has size `(114,606,2340,7)` in `(n,m,L,k)` order. Reachability uses `(694,2025,4705,3)`. The SAT recipe frontier retains both vectors. The 3SAT cycle tape has size `(843,2793,6714,3)`, so reachability dominates it. [Executable fixture](research/graph_deletion/verify_fallback_cnf.py)

The focused replay checked 44 Lean declarations, 72 budget requests and 150 graph requests, including all 16 cycle-search exhaustion requests. It compares all signed clauses and exact size vectors. Small cases cover 132 complete target inventories and 1,416 Lean encode/decode round trips. Stress cases check all 200 independently enumerated source masks by validating the emitted assignments against Lean's clauses and decoding each assignment. The proved inverse law identifies the unique extension for each decoded mask. [Lean receipt](results/graph-deletion-fallback-cnf-lean.json)

### Exact numeric compositions

After constant and cover-view checks, each of the eight graph and budget request pairs can feed the typed 3SAT reduction and its exact Subset Sum, Knapsack or Partition suffix. Lean composes both witness maps on the intermediate instances. The frontier compares the completed numeric item count, declared field widths and integer payload. It retains all nondominated candidates, including ties, and proves that every discarded candidate has a survivor no larger in any of the selected fields. [Finite frontier proof](research/graph_deletion/FiniteRouteFrontier.lean) · [Typed numeric routes](research/graph_deletion/DeletionFallbackRoutes.lean)

The executable compiler stores Sum and Partition weights in indexed vectors. It shares the no-cut check, evaluates positional digits with a Horner fold and uses the identity witness map when zero-tag expansion has no zero slots. Lean proves equality with the reference instances, including the declared integer widths. Materializing the final Partition weights avoids recomputing the anchor sum for each item read. [Partition implementation](research/graph_deletion/MemoizedPartition.lean) · [Numeric route implementation](research/graph_deletion/DeletionFallbackRoutes.lean)

The full replay audits 54 Lean declarations and compares 264 route requests across 11 source profiles. It covers 96 distinct primitive paths, including 12 listed in the route registry, and compares every emitted integer, size vector and frontier. Python checks 4,128 witness round trips and 75 complete small-target counts. Lean executes both maps for 990 witnesses. For the other 3,138, it checks that the packed assignment fits the output width, verifies target validity and decodes it. The proved inverse law identifies the unique corresponding forward image. The replay also checks ten standalone Partition normalization cases and all 35 of their witnesses. The numeric graph cases include a triangle for odd-cycle transversal and two disjoint directed cycles over budget as an infeasible control. [Full Lean and Python receipt](results/graph-deletion-numeric-routes-lean.json)

For exact emitted sizes let I be retained inputs, C the fixed false bit (0 or 1), A/O the shared binary AND/OR gates, X XOR gates, CM/CL the remaining raw user-clause count/occurrences, and S the unique prefix-OR splits. After constant folding and gate sharing:

    n' = I+C+A+O+X+S
    m' = C+3(A+O)+4X+CM+3S
    L' = C+7(A+O)+12X+CL+6S.

The arithmetic backend computes these recipe statistics without emitting clauses. The [formula programs](reduction_formulas.json) also record actual/promise widths, variable ID widths, witness widths and full destination vectors. Every audit compares symbolic expressions, the independent arithmetic backend and the emitted target.

### Signed dispatcher and both SAT widths

The shared dispatcher now starts from a signed bound on the ordinary raw mask. On normalized graphs it carries one exact witness type through negative, empty, zero, below-floor, tight-table, tight-block, slack-cover, budget-only, cycle and reachability branches. It checks reciprocal arcs directly and accepts checked forest-fan, odd-cycle-fan and directed arc-port views. A tight clique floor consumes the entire budget in the core. The inverse writes false to every omitted slot, even when the core slots are permuted or separated in the raw layout. The proof covers arbitrary normalized inputs to the typed compiler. [Signed dispatcher](research/graph_deletion/DeletionSignedCNF.lean) · [Core projection proof](research/graph_deletion/DeletionCoverSlots.lean)

The replay checks 43 declarations, 128 full target model inventories and all ten branch outcomes. It compares every emitted clause and the full `(n,m,L,k)` vector. Lean runs both witness maps for 430 witnesses and validates and decodes 152 additional targets. The compact-core fixture adds four round trips on noncontiguous slots. Python's discovery of cover and clique certificates is checked on these replay fixtures. [Signed dispatch receipt](results/graph-deletion-signed-dispatch-lean.json)

The extended numeric comparison includes every combination of four budget requests, three graph requests, both SAT widths and the choice to use or bypass a supplied certified cover. Lean proves that the 48-request menu is exhaustive for those choices. Its Pareto frontier keeps all ties and provides a componentwise bound for every omitted candidate after the fixed exact suffix to Subset Sum, Knapsack or Partition. Every candidate has both witness inverses on the original signed graph. Other cover certificates, different suffixes and different encoding families remain outside this comparison. [Signed route proof](research/graph_deletion/DeletionSignedRoutes.lean)

The route audit checks 16 declarations and all 288 requests across the three numeric destinations and the negative and tight reciprocal fixtures. It compares every emitted integer, size vector and frontier, independently counts 270 complete target inventories, and checks 288 Lean witness round trips. [Signed route receipt](results/graph-deletion-signed-routes-lean.json)

### Both positional numeric suffixes

The expanded menu compares 96 candidates per endpoint. Each of the 48 signed
CNF requests can use the uniform or mixed positional suffix. The comparison
uses the final numeric fields and payload. The Lean proof applies to all four
deletion kinds with a supplied checked cover or without a cover. It proves
that the 48 mixed alternatives retain every nondominated size vector.
Raw Partition can restrict the menu by the actual orientation divisor. Its
count is twice the source count on a nonempty tape, and equals it on the empty
tape. [Lean portfolio](research/graph_deletion/DeletionMixedPortfolio.lean) · [Reusable count and Pareto proof](research/mixed_radix/NumericPrefixPortfolio.lean).

The replay checks 2,592 final tapes and 3,168 independent target counts across
five positive and four negative source profiles. It covers an undirected edge,
directed digons including a checked reciprocal view, negative budgets, and an
empty graph. Lean executes 2,664 ordinary and 1,680 tagged round trips within
24 item bits. Python checks the witness maps on every replayed tape. There
are 384 positive raw comparisons where the target count is strictly larger
and division by two recovers the source count.
[Lean and Python receipt](results/graph-deletion-mixed-portfolio-lean.json).

### Cover discovery on raw graphs

The Lean compiler now computes reciprocal, forest-fan, odd-cycle-fan and directed arc-port views directly from the normalized graph and signed bound. The shared first-fit scan proves that every vertex occurs exactly once, every block is a nonempty clique, and the number of blocks is at most the graph order. Its compatibility test agrees with the bitmask subset test used by the Python partitioner. The existing shape and cover guards certify the discovered view before the signed dispatcher uses its exact witness codec. [First-fit proof](research/graph_deletion/DeletionGreedyCliques.lean) · [Raw dispatcher](research/graph_deletion/DeletionDiscoveredViews.lean)

The audit checks 37 declarations, 1,100 partitions on all undirected graphs through order five, and 1,166 graph/bound discovery decisions. The CNF replay covers all ten dispatch branches and 104 complete target model inventories, including explicit reachability requests at both widths. General correspondence with the Python program and minimum clique partitions remain separate proof obligations. [Raw discovery receipt](results/graph-deletion-discovered-views-lean.json)

### Bitmask partition and validation

Lean now proves that the bitmask first-fit loop produces the same ordered blocks as the list-based partition, for any sequence of in-range vertex labels. The executable guard accepts exactly the nonnegative block words that decode to disjoint, nonempty cliques covering every vertex, with no bits outside the declared order. The generated full partition always passes and the mask returned for each vertex agrees with its typed block owner. These results connect the Python partitioner's mathematical model to the clique floor used by the CNF dispatcher. [Bitmask scan](research/graph_deletion/DeletionBitmapCliques.lean) · [Validation proof](research/graph_deletion/DeletionBitmapCheck.lean)

The audit checks 31 declarations and matches Python on 1,100 full partitions, 1,099 partial partitions and 9,431 validation inputs, including 9,351 rejections. Three additional fixtures exercise dense rows and masks wider than 64 bits. The proof models ascending active labels and nonnegative integer masks. The Python graph parsing and dispatch as a whole still use cross-language replay. [Bitmask receipt](results/graph-deletion-bitmap-cliques-lean.json)

### Protected-cover guard and least fan widths

The packed protection test now agrees with the typed cover guard on every nonempty base. Two vertices have the same containing block word exactly when they have the same typed owner. Testing whether another block lies inside the union of the endpoints' neighbor words is equivalent to the typed protection predicate. The guard checks minimum width, then the clique floor, then the protection condition for one-copy internal bundles. An accepted guard supplies the existing exact witness condition. [Packed protection](research/graph_deletion/DeletionBitmapProtection.lean) · [Guard equality](research/graph_deletion/DeletionBitmapCoverGuard.lean)

With the labeled base and its first-fit partition fixed, write `r=n-q` for the clique floor and `k` for the budget. At `k>r` the least width is `k+1` on every edge. At `k=r>0` it is two on internal edges that lack a protecting block and one elsewhere. Below the floor and at zero budget, one copy per edge suffices. Guard acceptance is equivalent to meeting these bounds componentwise. The constructed least widths attain simultaneous minima in the undirected fan's emitted sizes `n+W` and `m+2W`, where `W` is the sum of widths. The exact witness condition retains the optional deletion slots at general budgets. At the clique floor the core consumes the budget. [Width and size minima](research/graph_deletion/DeletionCoverWidthMinimum.lean)

On the path `1-0-2-3` at budget two, the widths in edge order `(0,1),(0,2),(2,3)` are `(2,1,2)`. The fan has nine vertices and 13 edges. The uniform two-copy comparison has ten vertices and 15 edges. Both raw graphs were recognized by Python and their complete budget-two inventories agreed on all three core covers for forest and odd-cycle deletion. The formal audit checks 35 declarations, 24,917 graph-and-budget cases, six wider cases and eight attained minima. The size theorem concerns the fixed-base guard class. Above-floor widths can grow with the numerical budget, so their emitted sizes can be exponential in the bit width of a binary budget. [Audit and replay inputs](results/graph-deletion-bitmap-cover-guard-lean.json)

### Least sizes for guarded directed ports

Fix a nonempty labeled base, its first-fit partition and a budget. Write `t_i` for the least width of edge `i` from the preceding guard theorem. The guard checks the smaller of the two directional widths, so each direction requires at least `t_i` connectors. One direct arc and `t_i−1` length-two private detours attain both directional minima of `t_i−1` new vertices and `2t_i−1` arcs. Writing `D = Σ_i (t_i−1)`, the minimum order is `2n+2D` and the minimum arc count is `n+2m+4D` for a base with `n` vertices and `m` edges. Lean proves simultaneous attainment against asymmetric widths and detour-only choices in this fixed layout class. It also proves the same bounds for raw graphs with certified port labels. [Size and label proofs](research/graph_deletion/DeletionGuardedPortMinimum.lean)

At the first-fit clique floor, every guard-admitted port layout has an exact bijection between its raw arc-deletion witnesses and the core covers of that size. The core consumes the budget, which forces every connector-cut bit to zero. At general budgets the exact codec includes the optional connector cuts. On the four-vertex path at budget two, the widths `(2,1,2)` give 12 vertices and 18 arcs. Uniform width two gives 14 vertices and 22 arcs. Python recognizes both and finds exactly three raw deletion witnesses in each complete inventory. [Lean and Python audit](results/graph-deletion-guarded-port-minimum-lean.json)

### Certified raw port emission

The directed-port constructor now provides its own raw arc tape and label certificate in Lean. The typed vertex and arc inventories contain each item once. Their ranks therefore name every raw coordinate, and the arc at each rank has the certified endpoints. On a base with distinct edges oriented from smaller to larger labels, the emitted graph is simple and loopless. Applying the same constructor to the minimum layout proves attainment on raw graphs and gives both tight-budget witness inverses without an external shape certificate. [Emission proof](research/graph_deletion/DeletionPortEmission.lean)

The replay compares emitted endpoints and designated arc slots against the production Python emitter for the empty bases and all absent, one-copy and two-copy edge choices through order four. It also checks the guard-minimized layouts and complete tight-budget witness inventories. Python sorts the raw arc tape, so the comparison uses endpoint pairs to match slots. [Emission replay](results/graph-deletion-port-emission-lean.json)

### Sorted ports through the signed compiler

Lexicographic normalization of an emitted port graph preserves its arc inventory and gives the unique sorted tape with those arcs. Lean constructs the new arc index for each old endpoint pair and proves that a cut bit follows the same arc in both directions. The induced bijection preserves acyclicity and the deletion bound for every raw mask. Normalization preserves both coordinates of the attained size vector on the fixed base. [Normalization and slot proof](research/graph_deletion/DeletionPortNormalization.lean)

The signed compiler can consume the normalized graph with its producer-supplied shape and guard certificates. Both SAT widths have exact witness maps on the sorted raw coordinates, including optional cuts at slack budgets. At the clique floor, composing with the tight port codec gives a direct bijection from minimum core covers to the resulting CNF models. The replay compares Python's sorted tape, internal slots, exact clauses and full model inventories. Arbitrary-graph discovery remains a separate proof obligation. [Composition proof](research/graph_deletion/DeletionNormalizedPortCNF.lean) · [Cross-language replay](results/graph-deletion-normalized-port-cnf-lean.json)

### Raw port recognition

The first scan proposes an entry whenever it has one outgoing neighbor and its incoming degree differs from one. The scan returns all proposals in label order exactly when every proposed exit has one incoming neighbor and its outgoing degree differs from one. Two proposals with valid exits and distinct entries cannot share a port, so the occupancy test cannot reject an otherwise valid scan. Permuting the raw arcs leaves both the seed scan results and the final sorted pairs unchanged, including the pendant pairs recovered by the second pass. [Seed and pair proofs](research/graph_deletion/DeletionPortSeeds.lean)

For an arbitrary raw directed graph, Lean characterizes acceptance of the candidate the parser computes. The arc tape, core pairs and base must be nonempty, and the budget must be positive. The labels must cover every raw vertex and arc exactly once and give each arc its correct endpoints. The lesser width of each pair of directions must meet the first-fit guard's bound. Every accepted arc name resolves to its actual index in the raw tape. These conditions are necessary and sufficient for this recognizer. Two disjoint one-copy edges at budget one provide a boundary case. Their emitted layout meets the below-floor width guard, yet the recognizer finds no seeds and offers no cover view. [Acceptance proof](research/graph_deletion/DeletionPortRecognition.lean) · [Raw replay](results/graph-deletion-port-recognition-lean.json)

### Directed inventory and detour scans

For a simple raw arc tape, the shape certificate is equivalent to the directed inventory test on the same reconstructed candidate. The vertex list must have the declared length and cover every vertex. The arc list must contain each endpoint pair exactly once and have the same endpoints as the raw tape. Lean derives the typed-to-raw slot bijection using the actual first-index lookup. The bijection works for every permutation of the raw tape. [Inventory equivalence](research/graph_deletion/DeletionPortShapeInventory.lean)

A certified shape gives every unused vertex exactly one predecessor and one successor. They are an exit and an entry of distinct core pairs. An arc from a core exit to an occupied vertex must also end at another pair's entry. Lean equates the detour list in each direction with the ascending-vertex scan that uses those singleton-neighbor checks. The directional width is the length of that list plus the direct-arc indicator. The width guard guarantees a reverse connector for every connector the scan finds. The replay compares whole scan inventories and directional counts with Python, including a one-way layout whose inventory is exact and whose reverse-connector check fails. [Scan conditions and counts](research/graph_deletion/DeletionPortScanConditions.lean) · [Cross-language replay](results/graph-deletion-port-scan-conditions-lean.json)

The audit checks 29 declarations, all 70 loopless digraphs through order three, and 17 additional graph and budget cases. It matches 124 reconstructed arcs across 12 complete shapes. Five fixtures also pass the width guard. [Audit counts](results/graph-deletion-port-scan-conditions-lean.json)

### Complete directed scan

The ordered scan model emits paired vertices first, then unused vertices in label order. Its arc list starts with the internal arcs, follows with the two arcs at each private detour, and ends with direct arcs in exit and neighbor order. For any certified simple raw tape, Lean proves both full lists are permutations of the required inventories. In particular every raw arc occurs once. [Ordered scan and inventory proofs](research/graph_deletion/DeletionPortWholeScan.lean)

Conversely, valid endpoint roles and matching scan inventories reconstruct the shape certificate. Lean identifies each private detour by its direction and its vertex's place in that direction, and recovers every direct and internal arc. The executable scan check equals the label-based shape check for every nonempty simple raw tape. The recognizer theorem adds the positive budget, nonempty core and base, and the same directional width guard. The replay compares the full order of the scan output with the Python loops. [Converse and acceptance](research/graph_deletion/DeletionPortWholeScanConverse.lean) · [Executable checks](research/graph_deletion/DeletionPortWholeScanCheck.lean) · [Replay](results/graph-deletion-port-whole-scan-lean.json)

The audit checks 33 declarations and all 4,166 loopless digraphs through order four. It compares exact list order whenever a scan succeeds. Seventeen additional cases check the shape and certificate decisions, including 122 arcs in matching scan inventories. [Audit counts](results/graph-deletion-port-whole-scan-lean.json)

### Counted bundles and returned views

Each accepted detour or direct arc contributes one event to the ordered pair of core indices. Lean proves that the frequency of each key is its directional width. A reciprocal event inventory gives the same ordered base edges as the typed layout. Taking the smaller count in the two directions gives each bundle width supplied to the guard. Core arc indices come from the original raw tape. [Count events](research/graph_deletion/DeletionPortEvents.lean) · [Bundles and core indices](research/graph_deletion/DeletionPortBundles.lean)

On a clean raw directed graph, the count-and-scan model gives the same optional returned view as the Lean discoverer. This equality includes rejection, ordered core slots, base edges, and the total slot count. The free slots are the complement of the core slots in that range. The replay captures the actual ordered arguments to the Python guard and checks its returned metadata, including relabeled inputs. It also compares each returned fixture view's count and model enumeration with exhaustive raw masks. [Returned-view proof](research/graph_deletion/DeletionPortReturnedView.lean) · [Python replay](results/graph-deletion-port-returned-view-lean.json)

The audit checks 41 declarations and 23 graph and budget cases. It matches 108 count events and 22 bundles across 12 calls to the Python guard. The 11 returned views match the Python count and enumeration across 1,049 raw masks. [Audit counts](results/graph-deletion-port-returned-view-lean.json)

### Undirected fan assignment and inventories

For each vertex outside the selected core, the fan scan must find both core neighbors and the base edge joining them. On every loopless tape this local condition is equivalent to the typed shape check. The Lean proof also shows that different groups cannot claim the same satellite and that the reconstructed vertex labels are injective. On normalized simple tapes, the emitted vertices and canonically oriented edges are permutations of the full raw inventories. For (W) satellites, the raw order is the core order plus (W), and the raw edge count is the base edge count plus (2W). [Assignment proof](research/graph_deletion/DeletionFanScanShape.lean) · [Inventories and size identities](research/graph_deletion/DeletionFanScanInventory.lean)

The structural scan and the bitmap guard give the same acceptance result as the typed parser. On acceptance, the existing cover equivalence preserves ordinary deletion masks in both modes, including optional satellite slots when the budget has slack. The replay compares the ordered groups and tapes, the actual Python guard arguments and the full returned view fields. It covers all simple undirected graphs through order five and additional signed-budget and relabeling cases. It compares count and enumeration on every returned fixture view with exhaustive raw masks. [Guard and witness proofs](research/graph_deletion/DeletionFanScanGuard.lean) · [Lean and Python receipt](results/graph-deletion-fan-scan-lean.json)

### Ordered fan reconstruction through SAT and 3SAT

On an undirected tape whose endpoints and edge list are sorted, filtering the raw list for core edges gives the typed base in exactly the same order. Looking up the core labels recovers the recorded indices. Scanning the remaining vertices in label order recovers each satellite group and its width. Lean proves equality of the complete vertex and edge lists emitted from those groups. [Ordered groups](research/graph_deletion/DeletionFanScanOrder.lean) · [Emitted tapes](research/graph_deletion/DeletionFanOrderedTapes.lean)

The scan and guard return the same optional cover view as typed discovery. Substituting that view producer into the signed dispatcher preserves the entire result for every budget request, graph strategy and supported SAT width. The equality covers fallback branches as well as fan branches, with the original raw masks as the source witnesses. The replay compares the actual Python guard arguments and returned fields, then checks the signed clauses, exact sizes and complete target model sets on all ten branches. [Dispatch proof](research/graph_deletion/DeletionFanScanDispatch.lean) · [Lean and Python receipt](results/graph-deletion-ordered-fan-dispatch-lean.json)

### No-cut test from a certified cover

A cover view that preserves the raw mask gives a pointwise equivalence between the graph predicate and its base cover predicate for every mask within the budget. The empty mask fits every natural budget, and it covers the base exactly when the edge list is empty. Lean checks the mask-preservation hypothesis for the two fan modes, reciprocal directed vertex deletion, and directed arc ports. [General proof](research/graph_deletion/DeletionMaskCoverDispatch.lean) · [Discovered views](research/graph_deletion/DeletionDiscoveredMaskCover.lean)

For positive signed budgets with nonempty slots, the executable dispatcher can take the no-cut verdict from the certified view without constructing a reachability circuit for that verdict. When discovery supplies no view, it uses the usual signed dispatcher. Lean proves equality of the complete compiler result for both SAT widths and every recipe request. The bounded replay compares all ten branches with Python, including empty certified bases and nine- and twelve-vertex odd-cycle fans at both widths. [Lean and Python receipt](results/graph-deletion-mask-cover-dispatch-lean.json)

### Direct no-deletion checks

The signed Lean compiler tests the empty mask on the input graph when no certified cover supplies the verdict. Both directed modes use a bitset closure of the raw arcs. Odd-cycle deletion uses the same closure on parity copies. Forest deletion merges component labels and stops if an edge closes a cycle. The proofs identify these answers with the previous circuit verdict on every clean input tape. [Reachability proof](research/graph_deletion/DeletionNoCutReach.lean) · [Forest proof](research/graph_deletion/DeletionNoCutForest.lean)

The negative and empty-slot guards precede the graph check, and a certified cover continues to use base-edge emptiness. Lean proves equality of the entire signed selection for every budget and graph strategy at both widths, including clause order and the two exact witness maps. The fallback can construct a reachability candidate for output or recipe comparison. This proof applies to the Lean compiler. The Python compiler is compared by replay. [Dispatcher proof](research/graph_deletion/DeletionDirectNoCut.lean)

The audit checks 40 declarations and 10,532 empty-mask decisions, covering all labeled loopless digraphs through order four and all labeled simple undirected graphs through order five in the applicable modes. It compares 158 complete target inventories on ten branches. Eight additional fallback comparisons include an 11-vertex odd cycle, a 16-vertex undirected path at zero and positive budget, and a 16-vertex DAG. The audit peaked at 962 MiB. [Lean and Python receipt](results/graph-deletion-direct-no-cut-lean.json)

### Exact scores before CNF emission

The automatic Lean dispatcher compares the cycle and reachability recipes by the exact vector `(L,n,m,k)` of literal occurrences, declared variables, clauses and maximum width. The score for a guarded program adds each defining block and assertion in its own coordinates. Earlier blocks retain their row lengths under relabeling, so the count can be computed without flattening the program into a target tape. [Program scores](research/graph_deletion/DeletionProgramScore.lean)

A direct cycle row of width `w` contributes one clause of width `w`. Fresh-prefix 3SAT lowering introduces `h = max(w-3,0)` variables and the row contributes `1+3h` clauses, `w+6h` occurrences and width `min(w,3)`. These formulas include an empty row. The direct bound contributes `binom(s,k+1)` identical-width rows for `k<s` and zero otherwise. The score uses the binomial count and multiplication to account for those rows. [Direct cycle and prefix scores](research/graph_deletion/DeletionBareCycleScore.lean)

For positive uncovered requests, the selector invokes the emission thunk only for the chosen graph recipe. It compares eligible budget modes using their program scores. Lean proves equality of the full signed result with the preceding dispatcher, including ties, ordered clauses and both witness maps. The minimum applies to the automatic comparison over its eligible recipe menu. The program-based scores still require construction of the guarded programs. [Selector proof](research/graph_deletion/DeletionMeasuredChoice.lean) · [Signed compiler](research/graph_deletion/DeletionMeasuredSigned.lean)

The audit checks 48 declarations and 158 complete target inventories on ten branches. Sixteen arithmetic score comparisons include a bound of `2^128` and a direct recipe with over `2^90` clauses, evaluated without emitting its tape. Peak audit memory was 963 MiB. [Lean and Python receipt](results/graph-deletion-measured-fallback-lean.json)

## Registered raw witness routes

Each of the 64 GD03 recipes starts with the native deletion mask in canonical vertex or arc order and ends with an ordinary CNF assignment. Lean checks the signed budget dispatch, both inverse laws and composition through the registered endpoints. The recipes cover the requested clause widths and budget encodings, with the cycle and reachability choices supported by each deletion family. Where a route then uses the positive NAE phase, the proof recovers the source count by division by two.

The direct GD02 map from 3SAT to DFVS replaces each conflict edge by both orientations. For a live conflict graph with \(n\) vertices, \(m\) edges and bound \(k\), the result has exactly \((n,2m,k)\). The signed false branch uses the empty graph at bound \(-1\). On the same vertex labels, any loopless directed graph that realizes the cover predicate for every deletion mask must have both orientations of every input edge. The mask retaining only that pair forces a directed two-cycle. Thus \(2m\) is the attained arc minimum in this class. [Signed compiler](research/graph_deletion/DeletionRegisteredCompiler.lean) · [Reciprocal proof](research/graph_deletion/DeletionReciprocalCompiler.lean)

The audit checks 135 registered exact routes and eight factor-two routes. It compares labeled output, size and witness maps on 696 profiles, including 531 complete target inventories. Every counted route includes an empty graph at bound zero. The exact CNF has one assignment, the NAE target has two, and both decode to the empty deletion mask. [Lean and Python receipt](results/graph-deletion-registered-routes-lean.json)

## Native search and transfer scope

The deterministic native solver finds an obstruction cycle and branches on its first deleted undecided slot. Earlier slots in that branch remain retained. These branches partition solutions, preventing the overcount from naive overlapping cycle branches. Once the residual graph satisfies the predicate, remaining slots are free choices under the remaining budget.

Counting uses truncated cardinality polynomials, independent connected components or directed SCCs, and exact binomial factors for free slots. Cross-SCC arcs are free for directed arc deletion. A checked cover view transfers conflict-bitset search and bounded independent-set counts into the native deletion solver, with optional choices weighted by their remaining-budget binomial sum. Clique-component factoring counts 100 independent Boolean choices without enumeration. The independent verifier uses Kahn elimination or parity disjoint sets, separately from the search obstruction logic.

Concrete transfers are recorded as GT25-GT27 in the [ledger](TRANSFER_LEDGER.md): disjoint obstruction branching and polynomial counting; checked cover structure and weighted kernels; and functional row elimination into SAT. Static obstruction clauses and exact graph recognition are implemented. General assumption-dependent learned reasons, complete handbook-technique transport and competition-level performance remain research work.

## Reusable cases and finite evidence

[41 portable fixtures](fixtures/deletions.json) cover empty/negative/zero bounds, triangles, even/odd cycles, dense graphs, DAGs, directed two-cycles, isolated vertices, multiple SCCs, redundant deletions, slack gadget fibers and full arc budgets. Fourteen malformed cases join the shared invalid-input library. Every new primitive has a named positive counting fixture. No new nonbijective primitive is admitted in this wave; the existing strict-count policy still applies to every such algorithm in the registry.

[Native tests](tests/test_deletion_native.py) check all undirected graphs through five vertices and directed graphs through four, across the documented signed bounds: 83,763 graph/bound cases. The arc-deletion oracle covers 532,181 graph/subset configurations using an independent topological-order check. [Encoding tests](tests/test_deletion_encodings.py) include 416 cardinality cases, 10,496 tiny outgoing recipe audits, and 3,452 incoming audits from 863 CNFs, including every subset of all eight three-literal clauses. Independent eligible-subset target oracles, inverse laws, relabeling, ambiguous table rejection, 128-bit bounds, polynomial fallback and constructor independence are checked.

The original family receipt records the bounded solver and encoding tests. The all-family grid and complete suite provide separate evidence. The focused Lean audits above cover the shared budget lemmas, undirected fan, directed ports and isolated arc-tag construction. [Original family receipt](results/family_deletions.json)
