# Graph deletion: exact witnesses, constructions and native counting

Ranks 44-47 share a [relation](families/deletions.py), [obstruction search](families/deletion_search.py), [checked graph views](families/deletion_views.py) and [functional SAT compiler](encodings/deletion_cnf.py). They add four nodes to the family atlas. The 899-record objective remains active.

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

`GD01`: raw vertex cover to directed feedback vertex set replaces each undirected edge by both arcs. Parameters are n_v'=n_v, m_a'=2m_e, k'=k. A remaining edge is a directed two-cycle; absence of all remaining edges is equivalent to acyclicity. The same vertex vector is the witness in both domains, for every signed bound. This observation also appears in the primary solver source [P87, SEA 2023](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SEA.2023.10). Its complete optimization solver has additional reductions whose counting behavior is a separate obligation. No upstream code was copied.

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

The end-to-end audit compares 33 labeled targets, 27 complete target witness sets and 66 witness round trips with the registered Python reductions. The cases include no clauses, an empty clause, duplicate and tautological clauses, and the formula with all eight ternary clauses. The same audit checks the factor-one witness compositions of the 51 registered routes whose other stages have typed proofs. The graph-only parser proof and the remaining typed route chains remain open. [SAT source audit](results/graph-deletion-sat-source-lean.json)

Lean separately verifies the one-copy decision construction from 3-SAT and proves its simultaneous vertex and edge minima within the fixed-base fan and direct-port classes that require a positive bundle on each edge or direction. The replay compares 33 labeled decision targets and enumerates 27 complete inventories. For the isolated-variable control, the exact targets each have two witnesses. The smaller one-copy targets have three for FVS, three for OCT and four for directed FAS. [Decision proof](research/graph_deletion/DeletionSatDecision.lean) · [SAT source audit](results/graph-deletion-sat-source-lean.json)

### Division for directed feedback arc set

An unused-variable port pair with only direct connectors forms an isolated directed four-cycle. At the tight budget, the other blocks still force one retained core vertex each. In an unused-variable component exactly one arc must be deleted. Its four choices encode the Boolean value and one independent tag. Deleting a designated arc gives tag zero. Deleting the outgoing connector for the same base vertex gives tag one. The inverse reads the endpoint and the arc type in canonical arc order.

Removing all `A` unused-variable detours gives `2N` vertices and `N+2M` arcs with the same budget `K`. This saves `2A` vertices and `4A` arcs relative to the registered exact layout. The one-copy decision size bound also applies to this division layout within the fixed-base positive-connector class. The FVS and OCT one-copy component has three choices where the source has two, so it lacks a positive integer divisor in this template. [Tagged codec](research/graph_deletion/tight_cover.py) · [Size bound](research/graph_deletion/DeletionSatDecision.lean)

Lean proves that every connector cut at the tight budget belongs to an uncovered marked pair, with exactly one connector cut on that pair. Swapping each such cut with the designated arc preserves the budget and restores an exact core cover. The inverse reinstates the recorded cuts and proves the resulting graph is acyclic. This gives a bijection between complete ordinary target masks and SAT assignments paired with `A` independent bits, in normalized unused-variable order. The count is exactly `2^A` times the source count. The empty-clause branch gives an empty graph at budget `−1` with divisor one. The division variant remains a research codec. [Cut inventory](research/graph_deletion/DeletionPortInventory.lean) · [Product proof](research/graph_deletion/DeletionPortProduct.lean) · [SAT count law and exact recovery](research/graph_deletion/DeletionSatDivision.lean)

The Lean replay checks eight complete Python target inventories and 104 tagged round trips. The cases include three unused variables, interleaved used and unused variables, contradictory units with an unused variable, and an empty clause. Four satisfiable cases give a strict size saving and a divisor greater than one. The wider prototype replay checks 1,299 ordinary lifts over 519 inputs, including 24 complete target inventories. [Lean replay](results/graph-deletion-division-lean.json) · [Prototype replay](results/graph-deletion-thin-views.log)

### Exact minimum for directed ports

Fix the local-tuple base graph, the tight budget `K`, and the port construction with a direct connector and the same number of private length-two detours in each direction for every base edge. The detour count may vary arbitrarily between edges. Let `J` be the sum of these counts over base edges, counted once per edge. The target vector is `(2N+2J, N+2M+4J, K)`. Let `B` count the unused-variable pairs with zero detours. Lean proves that the count is exactly `2^B` times the source count, even when other pairs or edges have detours. Each tag is local to a thin isolated pair. Every detour survives in every feasible mask. [Witness factorization and size proof](research/graph_deletion/DeletionSatPortOptimum.lean) · [Cut inventory](research/graph_deletion/DeletionPortInventory.lean)

For a satisfiable input, exact counting requires at least one detour per direction on each unused-variable pair. A single thin pair supplies two target witnesses for every source witness, so no exact-count bijection exists for that candidate. The registered `J=A` layout therefore minimizes both vertices and arcs in this fixed-base class. One-copy decision and division use `J=0`, which minimizes both coordinates among positive connector widths. The exact lower bound uses a positive source count. Zero-count inputs can have exact count zero for smaller layouts as well. [Shared lower bound](research/graph_deletion/DeletionPortLayout.lean) · [SAT instance](research/graph_deletion/DeletionSatPortOptimum.lean)

The mixed-width comparison checks eight complete target inventories against Python, eight exact reference inventories and 46 tagged round trips. Two free variables give 4 exact masks, 8 masks with either one of the two pairs thinned, and 16 with both thinned. Doubling a protected edge gives the same count at a larger size. Reproduce with `python -m np.research.graph_deletion.verify_fan --port-optimum`.

### Exact minima for undirected fans

Fix the same base graph and budget and give each edge a positive number of satellites. If `W` is their total count, the shared feedback vertex set and odd cycle transversal layout has vector `(N+W, M+2W, K)`. On a satisfiable input, an unused-variable pair with only one satellite admits an additional witness. Keep both endpoints and cut the satellite in place of the chosen endpoint. The remaining component is a single edge. Lean proves that this move keeps the same budget and is valid in both deletion domains. It also proves that every ordinary cover still gives a distinct witness and the additional mask lies outside that image. Exact counting therefore requires at least two satellites on each unused-variable pair. The registered layout has `W=M+A` and attains both coordinate minima in this class. The decision layout attains `W=M`. [Shared splice proof](research/graph_deletion/DeletionFanSingle.lean) · [Lower bound](research/graph_deletion/DeletionSatFanOptimum.lean)

Lean also classifies the auxiliary deletions of every feasible mask in the class. Each deleted satellite belongs to an uncovered marked pair. Every thin unused-variable component has exactly one local cut among its two endpoints and the satellite, even with other thin components present. The complete Python census checks 16 mixed target inventories, 16 exact reference inventories, 44 ordinary masks and 40 extra masks. For two unused variables the mixed counts are 4, 6, and 9 as zero, one, or two pairs are thinned. Reproduce with `python -m np.research.graph_deletion.verify_fan --fan-optimum`. [Cut inventory](research/graph_deletion/DeletionFanInventory.lean)

Let `B` count the thin unused-variable pairs, `S` the SAT models, and `T` the target deletion masks. Lean constructs a bijection between target masks with `B` binary tags and SAT models with `B` ternary tags. It proves that exchanging the local choices preserves both the budget and the outside mask, with forest and bipartite validity checked separately. The law `T × 2^B = S × 3^B` gives exact recovery by multiplying `T` by `2^B` and dividing by `3^B`. If `S>0` and `B>0`, the reduced ratio has a nontrivial even denominator, so no integer fiber divisor exists. The result covers every positive width schedule on the fixed base of a live normalized input, including a zero model count. The signed empty-clause branch uses the earlier empty target. [Witness product](research/graph_deletion/DeletionFanProduct.lean) · [SAT count law and recovery](research/graph_deletion/DeletionSatFanCounts.lean)

The count replay checks both inverse maps over 156 tagged words, with 16 complete mixed inventories and 16 complete exact references. The comparison independently checks the canonical slot order, all binary and ternary codes, and exact divisibility after scaling. Reproduce with `python -m np.research.graph_deletion.verify_fan --fan-counts`. [Count audit](results/graph-deletion-fan-counts-lean.json)

## Reverse encodings and structural elimination

`GD03` provides CNF and <=3-CNF outputs with cycle/reachability graph recipes and binary/unary/direct/auto cardinality recipes. Every internal gate has its full truth definition, so each accepted source vector extends uniquely. Encoders and decoders check both inverse laws on witnesses.

Constant cases eliminate every input bit when there is at most one possible source witness. Otherwise all raw deletion bits survive unless a checked structural proof makes them determined.

The graph-only cover recognizer checks bidirected graphs, triangle-fan graphs and port/path graphs, including their bundle sizes. It does not rely on construction metadata. For a recognized base graph, form a verified clique partition with q blocks. At most q vertices can be kept, so at least N-q original deletions are necessary. If this exceeds k, emit false. If equality holds, every clique must keep exactly one vertex and all optional deletion slots must be false. Encode base cover edges and one negative deletion clause per clique; no global cardinality network is needed. The raw size is n=N, m=M+q, L=2M+N. Unique prefix-OR splitting adds S=sum(max(block_size-3,0)) variables, 3S clauses and 6S occurrences for <=3-CNF.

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

For exact emitted sizes let I be retained inputs, C the fixed false bit (0 or 1), A/O the shared binary AND/OR gates, X XOR gates, CM/CL the remaining raw user-clause count/occurrences, and S the unique prefix-OR splits. After constant folding and gate sharing:

    n' = I+C+A+O+X+S
    m' = C+3(A+O)+4X+CM+3S
    L' = C+7(A+O)+12X+CL+6S.

The arithmetic backend computes these recipe statistics without emitting clauses. The [formula programs](reduction_formulas.json) also record actual/promise widths, variable ID widths, witness widths and full destination vectors. Every audit compares symbolic expressions, the independent arithmetic backend and the emitted target.

## Native search and transfer scope

The deterministic native solver finds an obstruction cycle and branches on its first deleted undecided slot. Earlier slots in that branch remain retained. These branches partition solutions, preventing the overcount from naive overlapping cycle branches. Once the residual graph satisfies the predicate, remaining slots are free choices under the remaining budget.

Counting uses truncated cardinality polynomials, independent connected components or directed SCCs, and exact binomial factors for free slots. Cross-SCC arcs are free for directed arc deletion. A checked cover view transfers conflict-bitset search and bounded independent-set counts into the native deletion solver, with optional choices weighted by their remaining-budget binomial sum. Clique-component factoring counts 100 independent Boolean choices without enumeration. The independent verifier uses Kahn elimination or parity disjoint sets, separately from the search obstruction logic.

Concrete transfers are recorded as GT25-GT27 in the [ledger](TRANSFER_LEDGER.md): disjoint obstruction branching and polynomial counting; checked cover structure and weighted kernels; and functional row elimination into SAT. Static obstruction clauses and exact graph recognition are implemented. General assumption-dependent learned reasons, complete handbook-technique transport and competition-level performance remain research work.

## Reusable cases and finite evidence

[41 portable fixtures](fixtures/deletions.json) cover empty/negative/zero bounds, triangles, even/odd cycles, dense graphs, DAGs, directed two-cycles, isolated vertices, multiple SCCs, redundant deletions, slack gadget fibers and full arc budgets. Fourteen malformed cases join the shared invalid-input library. Every new primitive has a named positive counting fixture. No new nonbijective primitive is admitted in this wave; the existing strict-count policy still applies to every such algorithm in the registry.

[Native tests](tests/test_deletion_native.py) check all undirected graphs through five vertices and directed graphs through four, across the documented signed bounds: 83,763 graph/bound cases. The arc-deletion oracle covers 532,181 graph/subset configurations using an independent topological-order check. [Encoding tests](tests/test_deletion_encodings.py) include 416 cardinality cases, 10,496 tiny outgoing recipe audits, and 3,452 incoming audits from 863 CNFs, including every subset of all eight three-literal clauses. Independent eligible-subset target oracles, inverse laws, relabeling, ambiguous table rejection, 128-bit bounds, polynomial fallback and constructor independence are checked.

The original family receipt records the bounded solver and encoding tests. The all-family grid and complete suite provide separate evidence. The focused Lean audits above cover the shared budget lemmas, undirected fan, directed ports and isolated arc-tag construction. [Original family receipt](results/family_deletions.json)
