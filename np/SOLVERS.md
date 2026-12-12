# Native solver program and transfer experiments

The [proof-producing decision solver](COMPETITIVE_SAT.md) runs CaDiCaL on DIMACS and provides optional, certified circuit reasoning recovered directly from CNF.

The goal is readable Python implementations of strong algorithmic ideas with measurable efficiency. Current deterministic baselines are DPLL/counting, directed predecessor/successor propagation, undirected edge include/exclude search with degree-two forced paths, proper-subtour cuts, a separate path DFS, and bit-bounded TSP cost-pruned DFS. They are not claimed state-of-the-art. Competitive comparisons must name the task, solver version, resource budget, benchmark distribution and metric.

The user-provided [full handbook and Knuth references](LOCAL_SOURCES.md) now anchor a [91-entry deterministic technique inventory](SAT_TECHNIQUES.md). It explicitly includes general/pure/matching/linear/balanced autarkies, lean kernels, look-ahead autarky clauses, advanced probing, elimination, structural reasoning, CDCL, and exact-counting architectures. This is a sourced review backlog, not implemented functionality. Fixed tie rules and schedules are the priority; randomized search/approximation remains separate.

The exact local Rubin paper has now been read. Reference DFS adds its F7/F8 residual reachability and F9 articulation checks; native Hamiltonian-path DFS, independent path permutations and the §3 universal-vertex reduction are implemented. The §7 counting extension currently handles a single spanning-path boundary interface, retaining multiplicities. [Source audit](RUBIN_AUDIT.md) and [directional technique ledger](TRANSFER_LEDGER.md) distinguish these mechanisms from a complete mixed-arc implementation or transfer of all 91 named SAT techniques.

The [structural SAT prototype](STRUCTURAL_SAT.md) adds periodic certified native graph checks and retains their clausal reasons across DPLL branches. It preserves full model counts under signed module renaming and extra host variables. A small benchmark demonstrates fewer nodes with one schedule and overhead with others. The experiment uses a supplied, checked module mapping; arbitrary pattern discovery and competitive CDCL integration remain future work.

## What `sat.py` contributes

Inspected definitions include literal-to-clause indexes (`getsatmap`), unit propagation, pure-literal handling, resolution/DP (`dp`), enumeration (`dpall`, `dpll`), experimental `cdcl`, SAT→3-SAT and monotone transformations, Hamiltonian admissibility checks, Hamiltonian/SAT encodings, SCC-based 2-SAT, and adapters for external SAT solvers.

The new package reuses the concepts and keeps the original file unchanged. It does **not** import `sat.py`, which calls `smallest_counter_example()` and `test_sat()` at module level and references external packages/local directories. A test uses AST selection to execute only the reviewed 3-SAT transform and checker definitions.

Specific audit items:

- `sat_to_tsat_clauses` calls `max(vs)` for an empty variable set, returns `None` for an empty clause, and does not carry a declared unused-variable universe. The new interface handles all three explicitly.
- Its comment about added clauses does not distinguish the decision and counting-preserving variants. Exact counts are R02D/R02P in the atlas.
- Pure-literal assignment preserves existence, not general model counts. Resolution existentially eliminates variables; counting their assignments requires extra information.
- `cdcl` contains debugging/experimental conflict logic; its name is not evidence of a tested modern CDCL implementation.
- The legacy `check_hamiltonian_path`/`check_hamiltonian_cycle` check lengths and adjacency but do not explicitly require a permutation of all vertices. New `Graph.accepts` rejects repeated vertices and malformed labels.
- Legacy graph-ID assumptions still need audit. The new package uses dense 0..v-1 labels, position-ordered CNF decoding, and explicit rotation/reversal conventions; arbitrary external labels need a bijective adapter.
- Preserve the commented Hamiltonian counterexamples as regression leads; do not silently discard failed gadget variants.

## Native algorithm roadmap

Implemented graph mechanisms and finite checks are described in [HAMILTONIAN.md](HAMILTONIAN.md) and [K4.md](K4.md). [TECHNIQUE_TRANSFER.md](TECHNIQUE_TRANSFER.md) records directed and undirected partial-state traces, including 729 triangle arc contexts and 729 K4 edge contexts. Both graph solvers accept native required/forbidden decisions. Python array copies at branches favor clarity; reversible trails, persistent learning and held-out performance comparisons remain future work.

These are implementation candidates, not new complexity or best-known-bound claims. Primary reading is linked in [PAPERS.md](PAPERS.md).

| Domain | Independent reference solver | First efficient native implementation | Later research direction |
|---|---|---|---|
| SAT / 3-SAT | Full truth tables | DPLL with unit propagation; then watched-literal trail | First-UIP CDCL, restarts, phase saving, clause minimization/deletion; compare current competition solvers. |
| #SAT | Truth-table counts | Counting DPLL with explicit free variables | Component decomposition/caching, counting-safe preprocessing, knowledge compilation, certified counts. |
| Directed Hamiltonian | Permutations / subset-state DP | Successor/predecessor constraints, forced arcs, reversible trail, early subtour rejection | Explained cut propagation, reachability/SCC checks, hybrid DP/branching; audit Rubin's rules. |
| Undirected Hamiltonian | Canonical permutation enumeration | Degree-2 propagation, forced paths, premature-cycle rejection | Connectivity/cut deductions, articulation tests in residual structures, symmetry-aware enumeration. |
| TSP / ATSP | Held–Karp subset DP | Branch-and-bound with valid lower bounds | Assignment/1-tree relaxations, subtour cuts, branch-and-cut, native/small-instance hybrid. |
| Clique / independent set | All vertex subsets | Integer bitsets, branch-and-bound, coloring upper bounds | Degeneracy/order heuristics, decomposition, specialized sparse/dense strategies. |
| Vertex cover | All subsets | Branch on uncovered edge, reductions with explicit reconstruction | Matching lower bounds, kernelization, component branching; counting-safe variants separately. |
| Coloring | Enumerate k^v assignments | DSATUR-style branching, bitset domains | Clique bounds, explanation-based propagation, anchored symmetry conventions. |
| Exact cover / X3C | All indexed subfamilies | Algorithm X with smallest-column choice | Dancing Links, bitset exact cover, learned conflicts, component counting. |
| Set cover / hitting set | All subsets | Bitset incidence, branch on constrained element | Dominance with counting reconstruction, bounds, dual structure, decomposition. |
| Set packing / 3DM | All indexed subfamilies | Conflict bitsets and branch-and-bound | Hypergraph-specific propagation, matching/packing bounds. |
| Subset sum / partition | Enumerate indexed subsets | Bitset reachability for decision; count DP / meet-in-the-middle for counts | Time/space tradeoffs, sparse sums, low-memory methods; binary bit cost explicit. |
| Knapsack | All subsets | Capacity DP and fractional-bound branching | Meet-in-the-middle, core methods, item ordering; repeated item identities preserved. |
| Binary ILP / PB / QUBO | All Boolean vectors | Bounds propagation and branch-and-bound | Cutting planes, native cardinality/PB explanations, sparse operations; exact integer arithmetic. |
| MaxSAT | Enumerate full assignments and costs | Branch-and-bound with a verified admissible bound | Core-guided search and cardinality constraints, proof-aware optimization. |
| Dominating set | All vertex subsets | Closed-neighborhood bitsets | Specialized reductions and branching; count reconstruction for dominated/twin vertices. |
| Feedback sets | Enumerate deletions and verify DAG/forest | Cycle-driven branching | SCC decomposition, iterative compression, domain-specific kernels. |
| Steiner tree | Enumerate edge subsets | Terminal-subset DP for small terminal count | Bounds and cuts; canonical tree-witness counting distinct from connectivity. |
| Finite CSP / puzzles | Enumerate all domains | MRV, forward checking, constraint propagation | All-different matching, lazy clause generation, nogood learning. |
| Scheduling / packing | Enumerate assignments/orders for tiny cases | Bound propagation and branch-and-bound | Energetic/resource reasoning, symmetry-safe counts, explainable global propagators. |
| Remaining ranked families | Domain-specific brute certificate oracle | Implement after the witness relation is frozen | Current primary-literature survey before performance claims. |

Pseudopolynomial subset-sum/knapsack DP is not polynomial in binary input length. A Boolean reachability bitset does not count how many indexed subsets attain a sum. An optimization branch pruned because it cannot beat the incumbent may still contain many feasible witnesses and is not valid for ordinary threshold counting.

## Can Hamiltonian techniques improve SAT solvers?

[TECHNIQUE_TRANSFER.md](TECHNIQUE_TRANSFER.md) now specifies gadget-boundary and partial-state tracing for every proposed expansion. Its initial SAT/3-SAT prefix trace has executable truth-table/context tests; the earlier experiment table below remains a broader research program.

Yes as a research program: transferable ideas include reversible state, constraint-triggered queues, small-state caching, structural decomposition, useful branch choices, and explanations for deductions. The generality of an NP reduction alone does not imply a useful transfer or speedup. Test specific mechanisms:

| Experiment | Mechanism and concrete prediction | Correctness and evaluation |
|---|---|---|
| X01: forced edges ↔ cardinality propagation | Expose exactly-one predecessor/successor constraints directly; compare native propagation with pairwise and counter CNF. | Every forced/deleted edge needs a logically implied explanation; compare closure, conflicts, wall time, and counts. |
| X02: subtours ↔ learned nogoods | A chosen proper directed cycle C is invalid for a spanning cycle; learn `∨_(e∈C) ¬x_e`. | Check each learned clause against all tiny valid tours. Include time spent finding/explaining subtours. |
| X03: connectivity ↔ cut explanations | For a nontrivial vertex subset S, a Hamiltonian cycle must cross its cut. Generate valid cut constraints lazily. | Directed in/out constraints and undirected two-crossing constraints differ; enumerate small counterexamples before adoption. |
| X04: SAT learning → native Hamiltonian | Record reasons for edge decisions and propagations; learn from a contradiction and backjump. | Use a formal reason interface and replay learned exclusions with the independent oracle. |
| X05: exact cover ↔ watched support | Watch the remaining candidate supports of uncovered elements, updating only on relevant changes. | Maintain reversible support invariants; compare against eager scans with identical branch ordering. |
| X06: decomposition across domains | Multiply counts of independent components, factor free choices, and cache residual states. | Cache keys include all boundary and witness-projection information; ordinary graph components are not always independent for a global spanning tour. |
| X07: native bounds → Boolean search | Expose a clique/coloring/matching lower or upper bound as a sound pruning explanation. | A heuristic score may guide branching freely, but pruning must follow a proved bound or implied constraint. |
| X08: portfolio selection | Choose a native solver, a direct encoding, or a hybrid from cheap structural features. | Train only on development data; include feature extraction/transform time; report held-out performance and fallback completeness. |

[Ohrimenko–Stuckey–Codish's lazy clause generation](https://people.eng.unimelb.edu.au/pstuckey/COMP90046/resources/lazyj.pdf) provides a concrete precedent for combining native propagators with SAT learning. Full iff encodings preserve counts but may create more propagation work; smaller encodings can have multiple auxiliary completions. Projected counting is a separate possible remedy, with a separate API.

## Reproducible performance record

For every run record CPU/OS/Python, code hash/version, seed, timeout, memory limit, problem and witness convention, input/output sizes, parser time, construction time, solve/count time, decoding time, and certificate-check time. Report solved counts under a fixed budget, per-family distributions and geometric/median measures where appropriate. Censored timeouts remain visible. Never compare enumerating all witnesses against finding one without naming the different task.

Require correctness before profiling. Add one optimization at a time, keep the readable reference, measure its overhead and effect by family, and retain tiny minimized counterexamples. A fast Python implementation can be useful without outperforming highly optimized native competition engines.


## New classic domains and research priority

Ranks 6-10 now have native enumeration, solve and memoized count interfaces in [classic.py](classic.py); [contracts/formulas](CLASSIC.md) define all boundaries. Binary ILP uses exact interval bounds and forcing. Graph subsets use bitsets, coloring bounds and count caches. Exact cover uses minimum-support Algorithm X with indexed rows. [linear_transfer.py](linear_transfer.py) carries row-bound explanations into SAT under a certified binding. General cutting-plane conflicts, LP relaxations, full DLX and competitive clique kernels are not implemented.

[Transfer priorities](TRANSFER_PRIORITIES.md) rank ILP/PB and CP first, then parity/connectivity. [Lean priorities](LEAN_PLAN.md) target semantic composition and certificate checkers before mutable internals. These documents distinguish prior art from research proposals.

## Graph-deletion family

Ranks 44-47 now share native obstruction search, component/SCC counting polynomials and checked cover kernels. Full bounded subsets, including redundant deletions, remain witnesses. Exact reverse encodings can recognize and eliminate functional truth-row gadgets from graph structure. [Arguments, size maps and test scopes](GRAPH_DELETION.md). Dynamic SAT reason extraction and held-out comparison with leading FVS/DFVS/OCT solvers remain future work.

## Partition and long-walk families

Ranks 49, 51 and 52 add canonical clique blocks and all qualifying nonempty simple paths/cycles. Native structural count kernels and functional value-precedence/padding encodings are documented in [CLIQUE_PARTITIONS.md](CLIQUE_PARTITIONS.md) and [LONG_WALKS.md](LONG_WALKS.md). They are tested deterministic algorithms; competitive performance remains a separate benchmark campaign. The ranked prefix stays below independent edge-cover/biclique admission gaps.
