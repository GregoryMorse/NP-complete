# Gadget synthesis and exact optimality certificates

The [atlas](optimality_atlas.json) tracks 331 primitives and 2,500 ordered pairs. A gadget optimum specifies what may vary, what the interface must preserve and which cost is minimized. The [closure ledger](K50_CLOSURE.md) reports scoped route results separately from whole-cell optimality.

Every pair has at least one scoped audit. For 390 pairs the comparison
is a [finite portfolio](research/atlas/PORTFOLIO.md) of complete exact
programs, priced by final and cumulative serialized instance size. The
[raw witness limits](PARSIMONY_LIMITS.md) separately classify the 193
missing exact reductions. A size result under one counting convention
does not establish an exact map under another.

The [computed final-stage minima](research/atlas/basis/README.md) cover
289 of the 390 portfolios. The proofs use a shared algorithm for
single-record implication and separate prices for clauses, circuit gates
and wires, QUBO variables, palette vertices, rows and nonzeros. A second
argument for [conflict graphs](research/atlas/basis/AtlasConflict.lean)
charges a distinct clause to every forbidden pair. It permits arbitrary
equivalent CNFs on the original variables. The Steiner star shortcut
uses its complete-graph case.

A further 49 [compact Max Cut stages](research/atlas/square/README.md)
minimize vertices and edges simultaneously over arbitrary simple private
guards with one soft edge per clone. The direct-edge budget and normalized
signed polynomial are fixed.

The [permutation-cover theorem](research/atlas/covers/README.md) adds
25 graph stages. The computed graph is the unique least edge set
preserving all permutation covers. An edge needed only by subtours
can survive.

The [set obligation theorem](research/atlas/sets/README.md) adds ten
more. For each of four target relations, Lean proves identity on
witnesses and minimizes both the number of group tests and the total
incidences under mutual single-row justification.

The [six remaining classes](research/atlas/interfaces/README.md) add
17 comparisons. For example, the numeric proof derives every allowable
integer row from the primitive coefficients and bound. The color proof
tests whether the two endpoint domains share any color. This gives
**390 of 390** portfolio pairs a stronger final-stage result. The
earlier stages and the comparison class still matter.

## Examples of proved cross-problem minima

| Conversion | Fixed interface | Minimum and counting guarantee |
| --- | --- | --- |
| SAT → signed 1-in-3SAT | A binary OR on two distinct retained inputs. Signed triples may repeat literals. Constants are excluded. | [One helper and one triple](research/exact_one_reverse/ExactOneBinaryMinimum.lean). In exactly-one(¬a, ¬b, w), w must equal a AND b on every accepted input. The all-false input has no extension. The decision lower bound also covers exact maps. |
| SAT → signed 1-in-3SAT | The output z = a OR b must also be available for later gates. The three labelled bits a, b and z are retained. | [Three helpers](formal/NPFormal/RepresentationBounds.lean) and [three triples](formal/NPFormal/GlobalExamples.lean). The [implemented gate](families/boolean_gadgets.py) attains both bounds with one extension for each valid port assignment. |
| SAT → directed Hamiltonian Cycle | Five labelled slot roles and the prescribed forward and reverse path signatures | [Seven arcs with a required detour or eight with a bypass](HAMILTONIAN.md). This is an arc-support minimum. Optional detours can give different numbers of tours to different assignments. |
| Undirected → directed Hamiltonian Cycle | Same labels, arc deletion from the bidirected graph and an edge-local rule for every input | [Two arcs per edge](results/hamiltonian-arc-support-lean.json) for strict division. Each undirected cycle of length at least three has two orientations. |
| Independent Set → Vertex Cover | Any converter preserving the ordinary solution count | [Exactly n vertices in the worst case](research/witness_width/README.md). Every edgeless input with threshold zero has 2^n solutions. Edges and threshold widths have additional bounds when a competitor ties on order at these inputs. |
| SAT → Set Cover or Hitting Set | Fixed literal choices, with coverage preserved before the budget or certified repairs within budget | [Minimum obligations, incidences and largest obligation](research/paired_cover/README.md). The direct map drops pair requirements already forced by unit clauses. |
| SAT → Set Cover or Hitting Set on independent components | Paired slots, one total budget and agreement on budgeted selections. Mixed tests are allowed. | [All 278 truth tables up to three variables, unate blocks, implication cycles and their products](research/paired_cover/README.md#independent-components) attain all three minima. A nonempty predicate pays one extra test and two incidences for a free tag. |
| SAT → Dominating Set | Private variable blocks, two designated truth states and simple clause wires | [Three vertices and three edges per variable for decision, four and five for exact](research/paired_cover/README.md). A detached single-pick tag adds two vertices and one edge for strict division. |
| 3SAT → four graph deletion problems | Fixed kernel on used variables and detached components each requiring one deletion | [Minimum added vertices and edges](research/deletion_choices/README.md) for all free-bit counts and all three contracts. A single unused FVS bit costs four vertices and five edges for exact counts. Division by two saves an edge. |
| Signed or positive 1-in-3SAT → perfect 3-dimensional matching | Variable cycles, three private coordinates per clause, independent local inputs and one block per retained unused bit | [Seven triples per clause](research/matching_choices/README.md) for decision and exact counts. For any nonempty formula, two extra triples in total suffice and are necessary for strict division. An empty formula needs a separate four-triple tag. |
| Signed → positive 1-in-3SAT | Choose either polarity for each retained input. Preserve the substituted triples. Independent complement guards allow arbitrary auxiliary values per input. | [Only r mixed-sign inputs need complement wires](research/positive_bank/README.md). For r > 0, the guards need r+1 triples and two auxiliary wires, or three for strict division. For r = 0 only strict division needs an extra wire. |
| SAT → finite or binary CSP | Retain Boolean ports, arity cap three or two, arbitrary helper-free short clauses and one private star per wide clause. | [Six simultaneous minima](research/finite_tables/compiled/README.md) for decision and exact counts. A free bit and a doubled shortest wide clause give the strict tradeoffs. |
| All 50 sources → finite or binary CSP | Fix the incoming tables. Compare support pruning schedules or local positive tests preserving required rows and rejecting forbidden words. | [Six simultaneous minima](research/finite_tables/support/README.md). On satisfiable binary forests, preserving all assignments on the original variables suffices for tests on subsets of original scopes. An independent tag of two values attains strict division. |
| 3SAT → Exact Cover | Fix the variable pairs. Use three distinguished elements per ternary clause with one input and at least two helper marks apiece. Extra elements have degree at least three. | [Simultaneous minima](research/exact_cover_columns/tiles/README.md) in rows, elements and incidences. Decision costs (4,3,9) per ternary clause. Exact costs (5,4,12). One free row doubles the count for the entire live formula. |
| Exact Cover → Steiner Tree | Keep root edges at row cost. Choose uniform incidence weight, budget and independent tag multiplicities by universe size $u$ and maximum row size $d$. | [Sharp penalty and integer payload](research/steiner/rank/README.md). Exact uses $d$ and budget $u(d+1)$. Decision can use zero when $d≤1$ or $d=u$. Strict division requires one extra binary edge on profiles admitting covers. |
| SAT or 3SAT → signed NAE-3SAT | Keep the input labels, one global phase and independent clause blocks. Fix the first $k-3$ steps when $k>3$. | [Ternary minima for arbitrary private helpers](research/nae_reverse/fibers/README.md). Decision needs two rows. Any positive uniform count needs four. Both need one helper. Raw counts double and the pinned companion is exact. |
| Isolated OR → signed NAE-3SAT | $k≥3$ independent input ports and one reference, arbitrary signed triples and unrestricted private helpers. | [At least $k+1$ triples](research/nae_reverse/width/README.md) for positive uniform counts, even when the entire clause can be redesigned. Sharp for ordinary width three. Larger ordinary widths remain open. |
| Signed → positive NAE-3SAT | Fix the orientation, retained wires, phase header and indexed clause tests. Allow arbitrary simple positive triples and helpers in the complement bank. | [Two triples per mixed non-phase label](research/nae_reverse/aliases/README.md) are necessary and sufficient. The direct map is exact. Each incoming signed path keeps its own count contract. |
| Finite or binary CSP → three graph mapping problems | Fix block order, candidates and incidence predicates. Require strict increase alone to determine layer indices and every locally compatible pair on selected links. | [The path plus the incidences](research/layered_maps/README.md) minimizes all four graph counts. With uniform copies within each layer, doubling one layer gives every nondominated strict cost. |
| SAT or 3-SAT → precoloring, list and ordinary 3-coloring | Encode the input bit on colors 0,1 and the running OR on 1,2. Every update must work on all four input pairs and exclude a wrong output even with unrestricted helpers. | [One helper and five edges per update](research/color_path/README.md), with one extension. Fixed clause order and independent updates give vertex and edge-request minima. Pinned exact counts, a free color for divisor three, or a triangle for normalized exact and labeled divisor six. |
| One ternary clause → 3-coloring extension | Three Boolean ports, either sign on each, and three pins. Allow any private graph with no output port. | [Lean proves simultaneous minima](research/color_path/TERMINAL.md) in private vertices and edges. Decision takes (4,9), exact (4,11) and strict division (5,11). The strict construction has divisor three. |
| 3SAT → Independent Set, Vertex Cover and Set Packing | Retain variable pairs and independent clause cliques of partial assignments. Require local OR on all words. | [One choice per literal](research/subset_choices/README.md). Each width-d clause costs d(d+1)/2 conflict edges for decision and d² for exact. Strict division adds two vertices and one edge or, with a unit clause, one vertex and two edges. Packing uses one element per conflict. |
| SAT or 3SAT → Clique | Retain variable pairs and private clause blocks. Allow arbitrary local partial assignments. Join all different clause blocks completely. | [First true minimizes vertices and compatibility edges](research/subset_choices/README.md#minimizing-clique-edges) for decision and exact counts. For strict division, a shortest duplicated block and a free pair suffice. At shortest width three, duplicating saves edges exactly when the exact graph has fewer than 15 vertices. |

The first two rows explain why port choices matter. Write R for exactly one true literal. The reusable gate emits R(a, ¬z, u), R(b, ¬z, v) and R(u, v, w). The first two force u = z − a and v = z − b. The third excludes z = 1 when a = b = 0 and uniquely determines w otherwise. At the end of a clause the compiler only needs to enforce truth, so it can use the smaller terminal.

The matching row assumes independent clause patterns. Requiring a strict multiplier only on a [nonempty set of jointly possible patterns](research/matching_choices/README.md#when-clauses-constrain-each-other) reduces the overhead to one triple exactly when some clause has a fixed true position. The result uses the same local validity requirements and fixed unused-bit blocks.

The atlas fields `lean_scoped_route_components` and `unrestricted_witness_width` identify the applicable results per pair. The latter fixes the objective and count contract while allowing any competing construction. The complete encoded size and decision-only lower bounds remain open for these width comparisons.

## K=50 reusable proof program

The [closure ledger](K50_CLOSURE.md) separates component, primitive, layout and full-route obligations. The Lean core now verifies the finite-cover engine, canonical signed columns, four all-helper constraint bounds, complete signed-triple catalogue representation, eight fixed-slot exclusions and three positive-count helper lower bounds. Five catalogue proofs serve eight exclusions; prefix replay keeps the largest checks below the 2 GB cap. [Formal evidence](formal/verification.json). The [atlas](optimality_atlas.json) attaches current component evidence and its consumers without upgrading whole routes.

## Literature and the scope of the method

Trevisan, Sorkin, Sudan and Williamson, [Gadgets, Approximation, and Linear Programming](https://doi.org/10.1137/S0097539797328847), SIAM Journal on Computing 29(6), 2074-2097 (2000), [author manuscript](https://people.seas.harvard.edu/~madhusudan/papers/1996/gadgets-journ.pdf), is the confirmed lead (P91). Its introduction and gadget definitions explain LP optimization of weighted approximation gadgets and lower bounds from duality. That objective differs from minimizing our unweighted output sizes or enforcing unique extensions. Its finite-search arguments have hypotheses on the constraint family. They are not a theorem that every polynomial reduction has a small optimal gadget.

Read the [FOCS-version erratum](https://people.csail.mit.edu/madhu/papers/1996/gadgets-errata.pdf) together with it (P92). The broad finite auxiliary bound in the conference version was incorrect; the authors describe a counterexample with no finite optimum. The corrected hereditary-family lemma is narrower. This is a concrete reason to state the search space before claiming optimality.

That counterexample concerns their weighted approximation objective. For a feasible class measured by nonnegative integer clause count, a minimum exists by well-ordering. The remaining issues are a complete search space, a justified auxiliary bound and a checkable lower bound; the erratum does not say our integer clause minimum fails to exist.

Bergold, Scheucher and Schröder, [Finding hardness reductions automatically using SAT solvers](https://arxiv.org/abs/2402.06397), v1 (2024), and their [author repository](https://github.com/manfredscheucher/supplemental-completion-problems) are P93. Their completion-problem framework is another donor for automated gadget search and certificates. The abstract and repository description were reviewed; its full proof machinery and code have not been adopted.

## Implemented backend and three distinct contracts

The program now also has full signed exact-one and NAE triple catalogs, reference-bit decoders, canonical witness-column bounds, exact witness/set-cover checking, and checked proof transport across contracts. See [the three-contract Boolean program](optimality/BOOLEAN_PROOFS.md) for 178 audited profiles and unrestricted-helper local results. Triple occurrences, including repetitions, are preserved; CNF-only normalization rules below do not apply to exact-one or NAE literals.

The CNF backend in the [optimality package](optimality/) synthesizes Boolean projection gadgets. Fix b boundary bits x, h declared private auxiliary bits y, maximum clause width k, and the complete boundary truth table R. Slots remain declared even if unused. Its clause library contains every non-tautological, repeat-free clause of width at most k on those b+h bits, including the empty clause. Repeated CNF clauses/literals and tautologies cannot improve minimum clause count.

For a chosen CNF F, define the fiber

```
f_F(x) = |{ y in {0,1}^h : F(x,y) }|.
```

Every false boundary must have zero extensions. A true boundary must have:

| Contract | Required fiber | Counting interpretation |
|---|---|---|
| decision | at least 1 | Feasibility preserved; counts may vary with x. |
| exact | exactly 1 | Explicit bijection: project to x, with its unique y as inverse. |
| uniform | exactly q, with declared positive integer q | Target count is q times source count; divide by q. |

These are full boundary-fiber requirements. Equality or an integer ratio of aggregate sample counts is insufficient. Tests include fibers 4 and 2 whose total is three times a two-witness source; this fails a uniform-three claim. The nonparsimonious four-literal split has 24 target models against 15 source models, while the same-source exact version has 15. Its positive fibers are 1 or 2, so no constant division recovers counts in general.

The uniform-two OR3 toy has 14 models against seven, and a same-source exact example has seven. It deliberately retains a free auxiliary to exercise division. **It is not added as a useful reduction:** the ordinary three-variable identity dominates it when that extra slot is unnecessary. Contracts and fixed-slot scenarios must be matched before comparing sizes.

## The MIP and its exact semantics

For each candidate clause c, create binary selector s_c. For each complete assignment a, let K(a) be the clauses it falsifies. At a false boundary require sum(K(a)) s_c >= 1. At a true boundary introduce binary z_a and require

```
z_a + s_c <= 1             for every c in K(a)
z_a + sum(K(a)) s_c >= 1.
```

These inequalities force z_a=1 exactly when every selected clause is true at a: a selected falsified clause forces zero; otherwise the second inequality forces one. Sum z_a over auxiliary assignments at a fixed x and impose the desired fiber. This proves equivalence of feasible MIP solutions and gadgets in this frozen universe. It says nothing about gadgets outside the universe.

Gurobi minimizes clauses, then literals, using scalar weight W=1+sum of widths of all candidate clauses. A one-clause difference outweighs every possible literal difference. Its incumbent is re-evaluated with an integer truth-table checker. A numerical optimal status or zero MIP gap is recorded separately and **is not accepted as an independently checked lower-bound proof**.

The [finite Pareto search](optimality/frontier.py) uses every clause budget and exact literal feasibility, so it can find unsupported Pareto points that weighted sums can miss. Its completeness is explicitly bounded by fixed slots, width, contract and maximum clauses. Timeout/node exhaustion yields a partial frontier. We do not claim an exhaustive frontier over all auxiliary sizes, all targets or all polynomial algorithms.

## Independent lower bounds and checker soundness

[The checker](optimality/exact.py) enumerates subsets of the complete canonical library using integer bitsets. Its minimum-clause certificate contains a valid upper-bound gadget plus a replayable search rejecting every smaller subset. Literal minimization is separately replayed among formulas using at most that minimum number of clauses.

The mathematical completeness argument is:

1. For CNF, canonicalization removes duplicate clauses, repeated literals and tautologies without increasing clause count. Signed triple catalogs retain literal occurrences and only replace equivalent whole predicates by equal-cost representatives. Thus a minimum has a representative in the enumerated library.
2. Adding clauses only removes satisfying extensions. If a partial formula already has fewer than the required positive extensions at some boundary, every extension of that partial formula is infeasible. This justifies pruning both individual clauses and search nodes.
3. A clause that kills no currently surviving assignment is redundant in that partial formula and every stronger extension. Skipping it cannot remove a minimum witness.
4. Increasing clause indices enumerate every nonredundant subset once. Checking budgets 0 through M-1 therefore excludes every smaller feasible formula; a checked M-clause candidate achieves the lower bound.
5. With a literal budget, the same search excludes every formula inside both bounds. Every clause budget plus exact literal minimization yields the nondominated points inside the declared box.

A separate infeasibility certificate covers the case where the empty formula fails and every single clause already destroys a required positive fiber. No nonempty CNF can repair that loss. For OR4 with no auxiliary and width three, every clause false at 0000 is false at some satisfying boundary as well. This rules out the whole zero-auxiliary projection class, not just formulas up to a sampled clause count.

The certificate verifier recomputes the lower bound; it does not trust a saved search summary, digest, Gurobi log or claimed optimum. Digests identify inputs and code snapshots, not mathematical proofs by themselves. Interruptions are explicitly incomplete. The Python implementations have written arguments and adversarial tests. Separate Lean cover and representation engines now have soundness proofs and kernel-checked instances. General Python refinement, all remaining finite/Pareto searches and whole-grid optimality remain open.

## First exact results

A separate [human combinatorial lower bound](optimality/OR4_PROOF.md) proves the four-input exact, decision and factor-two infeasibility results without relying on enumeration. It also supplies short Boolean lemmas for the Lean handoff.

All rows preserve the named boundary bits and use the full width-at-most-three clause library. The literals column is minimized at the minimum clause count.

| Boundary relation | Private bits | Contract | Minimum clauses | Literals |
|---|---:|---|---:|---:|
| OR of four inputs | 1 | exact | 4 | 10 |
| OR of four inputs | 1 | decision | 2 | 6 |
| OR of three inputs | 1 | uniform factor 2 | 1 | 3 |
| OR of three inputs | 1 | exact | 2 | 4 |
| OR of three inputs | 0 | exact | 1 | 3 |
| z = a AND b | 0 | exact | 3 | 7 |
| z = a OR b | 0 | exact | 3 | 7 |
| z = a XOR b | 0 | exact | 4 | 12 |

OR4 with zero auxiliaries is infeasible in this projection class. OR4 with one auxiliary and uniform factor two is also infeasible: both auxiliary assignments would have to survive at every true boundary, and no width-three clause can isolate the false boundary. [Certificates and experiments](results/optimality/) and [verification evidence](results/optimality/verification.json) record the exact scopes. The OR4 exact frontier with at most four clauses contains (4 clauses,10 literals).

The original R02P single-clause construction attains the certified (5 variables,4 clauses,10 occurrences); R02D attains (5,2,6). These are confirmed optima within that local model, not new constructions. On OR5 with two private bits, Gurobi returns seven clauses and 17 occurrences, matching the existing construction. The independent lower-bound replay reaches its node cap, so that larger case remains **numerically optimized but independently unproved**. Even seven total slots already distinguish finding an incumbent from certifying it.

## An unrestricted input-size theorem inside a restricted compiler class

The OR4 result also proves a compiler theorem for every input size. Consider 4-CNF inputs with n declared variables and m raw clauses. Each independent replacement has four retained ports, any finite private helper count, and raw clauses of width at most three. It must satisfy its local contract on all sixteen independent boundary values before signed source wiring. Wired ports may alias, but raw emitted rows/occurrences are retained. Shared auxiliaries, cross-clause constraints, simplification and different witness coding are outside this class.

For exact compilers in this class, each replacement requires at least four clauses. Therefore every output has at least 4m clauses. R02P attains

```
variables = n+m; clauses = 4m; occurrences = 10m.
```

Every positive uniform replacement needs at least four clauses, ten occurrences and one helper. These bounds sum independently; the occurrence bound does not require fixing the clause count. Projection gives a witness bijection for every input size because each source model has one independent extension per exact block. PrivateLayout proves the actual coordinate allocation, signed wiring, ordinary-model inverse maps and emitted parameter sums. OR4Compiler compares those concrete competitor totals with the existing forward-ID compiler.

Decision compilers have simultaneous bounds (n+m,2m,6m), attained by the classical splitter; its extension count is assignment-dependent. Strict uniform competitors may add r global unused bits, with factor 2^r*product(q_i)>1. They need at least m+1 helper/free bits, so the simultaneous bound is (n+m+1,4m,10m), attained by one global free bit after exact compilation. A division bit per block would be larger for m>1. Strict padding is itself dominated by the exact construction and is retained as proof evidence rather than a new competitive portfolio entry.

These **template-optimal transformation theorems for every n,m are now Lean checked**, including the actual forward compiler, private-block emitted costs, signed decision semantics and both global-tag inverse maps. [Full quantified statement and validation](research/or4_compiler_layout.md). Isolated/recursive layouts, cross-clause methods and unrestricted SAT-to-3SAT optimality remain separate.

## Composition, graphs, arithmetic and solver transfer

If gadgets share only frozen boundary variables and use disjoint private witnesses, their fiber counts multiply for each source witness. Unique extensions compose; uniform factors q_i give division by product q_i. A source instance with m independent uniform-q replacements has factor q^m, including m=0. A general proof must also show every target witness projects to a valid source witness. Shared palette symmetries or helpers must be accounted for once, not multiplied accidentally.

For Hamiltonian gadgets, a boundary signature must specify permitted traversals, endpoints, orientations and connectivity states, including forbidden combinations. A local test of one intended traversal does not establish that every global Hamiltonian witness uses a gadget that way. Arithmetic templates likewise need bit-width and overflow hypotheses; fixed-width search alone does not prove all widths. These are the next backend/specification obligations, not features already implemented by the CNF backend.

A sum of locally minimal gadgets need not be a globally minimal transformation: shared structure, preprocessing and different encodings may improve it. Likewise a shortest route through our registered constructions is only optimal within that route library and its stated preconditions, not among all polynomial algorithms. A small gadget is not automatically the fastest solver encoding; propagation, degree, width and native explanation quality should remain separate scenario objectives. Optimality certificates help make technique-transfer interfaces precise but do not by themselves discover or validate a new solver heuristic.

## Lean handoff

The formalization boundary is deliberately small:

1. Define finite boundary/auxiliary assignments, canonical clauses, evaluation, and fiber cardinality.
2. Prove the MIP-selection semantics independently of its numerical implementation.
3. Formalize the checker's monotonicity, canonicalization and complete subset enumeration; prove checker acceptance implies the bounded minimum or infeasibility theorem.
4. Kernel replay is implemented for four cover minima and eight representation exclusions, with complete signed-triple catalogue bindings. Extend the proven engines to the remaining families and Pareto obligations. No full-grid proof is inferred.
5. Generic private-witness gluing, projection/inverse laws, product factors, shared phases and additive cost bounds are now proved. Instantiate them in concrete layouts after discharging local minima and representation hypotheses.
6. Define each graph/arithmetic interface and prove its gluing theorem before reusing its local certificates globally.

Larger independent lower bounds will need a proof-producing SAT/PB/MIP backend and an exact certificate checker, or a human combinatorial lower bound. A larger server can help search; it cannot replace that missing proof. No use of the .111 server was necessary for the current experiments.

## Reproduce and resource limits

```
python np/tools/run_optimality_examples.py
python np/tools/verify_optimality.py
python -m np.optimality --relation or4 --auxiliary 1 --contract exact --prove-literals
python -m np.optimality --relation or4 --auxiliary 1 --backend gurobi --prove-literals
python -m np.optimality --verify np/results/optimality/or4_exact.json
```

Standalone experiment workers install a hard **2,000,000,000-byte** OS limit before loading Gurobi. Windows uses a Job Object commitment limit for the worker and its descendants; POSIX uses an address-space limit. Failure to install a limit aborts. Gurobi additionally uses one thread, soft/hard solver allocation limits of 1.2/1.4 GB at this budget, and node spilling from 0.125 GB. See [Gurobi's memory guidance](https://support.gurobi.com/hc/en-us/articles/360013195772-How-do-I-avoid-an-out-of-memory-condition) and [Microsoft's Job Object documentation](https://learn.microsoft.com/en-us/windows/win32/api/winnt/ns-winnt-jobobject_extended_limit_information). The serial example portfolio shares one OS cap. Do not launch multiple independent 2 GB workers if the intended aggregate budget is 2 GB.

This backend also caps slots at twelve, falsification incidences at two million, default proof nodes at two million and time per search at thirty seconds. Memory accounting records peak committed bytes, not a claim about physical working-set size. The checked Gurobi examples used approximately 41-72 MB of committed job memory. The license works under Gregory's normal account; its rejection of the sandbox account was handled through the approved normal-user execution path.

The agreed topology after K=50 is [family hubs and spokes](HUBS.md), with reviewed dense local squares, directed hub bridges and scenario-specific direct shortcuts. This reduces duplicated constructions/proofs while retaining the logical endpoint space and explicit route costs.

## Count-spectrum bounds beyond retained ports

[cnf_spectra.py](optimality/cnf_spectra.py) and [RR009](RESEARCH_RESULTS.md#rr009-isolated-or5-recoding-and-size-minima) study unrestricted witness recoding of an isolated OR5 component. Arbitrary-CNF variable minima are proved in Lean, with matching exact/factor-two targets. The complete three-clause signature exclusion is kernel checked; the semantic support bridge and full occurrence minimum are now closed in Lean. These bounds are distinct from projection gadgets and do not certify the 50-by-50 grid. The guarded mixed-component compiler is experimental, with all source-to-target parameters and full finite count/inverse tests.

## General OR-k and semantic gadget reversal (2026-10-29)

Closed in Lean: all-k OR model ranks/counts; exact N>=k+1 and strict N>=k+2 for k>=4; used/free-coordinate bijections and count factorization; used support/L>=k+1 and 3M>=k+1 for every positive integer multiplier; the even-arity arithmetic witness induction and doubling variable recurrence; full OR6 exact (7,3,7) and strict (8,3,7) simultaneous minima; generic dependent-tag reconstruction and weighted counting. No arbitrary-k optimal attainment is asserted.

Open: concrete recursive CNF layouts, full whole-instance isolated allocation/refinement, the semantic recognizer's row/variable frontend, gadget scheduling/solver-performance experiments, and further local/Pareto adapters; the retained-port OR4 occurrence proof is closed. Generic unused-variable compression and the complete isolated OR5 signature/occurrence proof are now closed. No whole-grid optimality upgrade follows. See [OR family](OR_FAMILY.md), [counted reversal](GADGET_UNFOLDING.md) and research entries RR010-RR012.

## Recurrence without further bounded search

The [all-arity isolated OR recurrence](OR_RECURRENCE.md) now gives a canonical signed 2-CNF forest with N=k+floor(log2(k))+popcount(k)-2, M=N-R and L=2M. Its cost/depth and typed successor model/size theorems are Lean checked; full recursive implementation refinement and unrestricted optimality remain open. The construction-state frontier includes isolation pin count R: RR014 records a terminal dominance reversal after extension. These are local family improvements, with no whole-grid optimality upgrade.


The 2026-11-05 proof batch closes the isolated OR4 simultaneous exact (5,3,6) and strict-division (6,3,6) size minima in Lean, with the decision-only (0,0,0) target separately proved correct. The [actual-CNF bridge](formal/NPFormal/CNFCubes.lean) and [unit reconstruction/count proof](formal/NPFormal/UnitElimination.lean) are reusable. [OR4Optimality](formal/NPFormal/OR4Optimality.lean) checks the small arithmetic superset and connects it to arbitrary target domains and both actual typed witness maps. The guarded compiler and whole-route frontier remain separate obligations; complete retained-port OR4 minima are now closed below.


The isolated OR5 exact (6,4,9) and strict-division (7,4,9) simultaneous minima are now fully Lean checked. The final occurrence proof uses a reusable prime-divisor model-product obstruction and a symbolic four-support cut theorem; arbitrary declared universes and all positive multipliers are covered. Both ordinary typed witness maps and the separate decision-only target are proved. [Symbolic argument and prior-art scope](research/or5_symbolic_proof.md). Whole-host compiler, retained-port and route optimality obligations remain separate.
## Retained-core proof update (2026-11-05)

The retained-port OR4 decision vector (5,2,6) is now fully Lean checked over every helper count. Generic minimal-core/autarky, complete-world checker/minimizer and signed-slot bounds supply reusable proof components; at most two active helpers remain in a three-clause minimal zero-core. The all-helper uniform four-clause minimum is closed by monotone equal fibers and two-core full capacity. Private-unit per-fiber reconstruction, exact parameter partitions, two-world core capacity and omitted-cost bounds now close the complete retained exact (5,4,10) and strict (6,4,10) vectors, with actual witness maps. Independent raw-template OR4 compiler layouts are now closed in PrivateLayout/OR4Compiler, including the actual forward compiler and one global division bit; isolated/recursive layouts remain open. [Proof and scope](research/retained_or4_cores.md). This is a scoped component result, with no global route upgrade.


## Canonical Hamiltonian semantics and sizes

The four canonical H01 position encodings now have Lean-checked witness/count laws and exact construction parameters, including minimum-size false targets, root and undirected orientation constraints. Reusable pairwise exactly-one matrices, finite-variable CNF reindexing and weighted clause accounting supply the bridge. [Proof and scope](research/hamiltonian_matrix_proof.md). This is semantic/parameter closure; no lower bound over alternative Hamiltonian encodings or whole-grid optimum is asserted.


The [Hamiltonian symmetry follow-up](research/hamiltonian_symmetry_proof.md) now proves structural rotation/reversal/dihedral tags, typed count recovery and exact SAT/3-CNF sizes for noncanonical matrices, plus H04D's native factor-two map and doubled edge counts. Its n-vertex coordinate is optimal only under explicit injective source-vertex retention; edge/unrestricted optimality is not asserted. The seven uniform-count variants are now admitted with whitelisted source factors and explicit runtime reconstruction tags. H02 forced-path contraction and both ordinary witness inverses are now proved. The exact three-vertex path attains the simultaneous vertex/edge minimum (3n,2n+m) in the uniform simple port-template class. Generic unordered-edge accounting and the complete H02 parameter vector are proved. Port-gadget refinement and unrestricted optimality remain open. [Proof and scope](research/hamiltonian_split_proof.md).


## Hamiltonian/TSP cost closure (2026-11-05)

Generic positive unsigned-width minimality and weighted-sum shift, below-minimum and tight-support laws are proved. Both H05Z zero/one and H05 positive metric ordinary-tour bijections, counts and complete parameters are proved. H05Z attains the complete unsigned-format payload minimum under injective source-vertex retention; H05 has a separate positive-alphabet bound assuming nominal cost capacity at least two and budget at least target order. This is not optimality over all metric encodings or arbitrary reductions. The existing native tight-support branch has a proved semantic witness equivalence; mutable implementation and performance remain open. [Complete statement and independent boundary evidence](HAMILTONIAN_COSTS.md).


## Graph-subset dualities (2026-11-05)

All six direct clique/independent-set/vertex-cover maps now have arbitrary-size ordinary Boolean-subset bijections, finite count equality and full destination vectors for every signed threshold. Shared graph-complement cardinality, positive signed/common-field width minima and subtraction bit growth are proved. Retained-vertex/same-threshold format minima are separate from the stronger fixed-codec theorem: a graph independent of k, fixed labels/converter/bound map and pointwise correctness for all signed k force every offdiagonal adjacency bit. This proves matching edge counts and minimum fields in that class. Candidate witness inverses and factor-one uniqueness on positive instances are proved. Aggregate counts, a restrictive single threshold, alternate codecs, extra vertices and decision-only existence equivalence do not satisfy that class. [Statement, boundaries and limits](SUBSET_DUALITY.md). Subset ILP closure is recorded below; arithmetic CNF and native mutable-state refinements remain open.


## Direct subset-to-ILP closure (2026-11-05)

All three base subset-to-ILP maps now have actual integer-matrix semantics, both ordinary witness inverses, exact counts and complete piecewise destination vectors in Lean. Shared signed sums, field folds, unordered constraints and empty/singleton resolution close the compact and literal-reference forms. Proved impossible/unique cases use globally minimal false/true target formats; vacuous cardinality rows are removed. The compact identity-row base is simultaneously no larger than its literal reference in variables, rows, nonzeros, both signed widths and dense payload. General row minima, alternate Boolean codecs, sparse formats, arithmetic CNF and native solver refinement remain open. [Statements, exact formulas and tests](SUBSET_ILP.md). These component results do not close whole-grid optimality.


## Boolean ILP polarity and field-frontier closure (2026-11-05)

All six registered V03/V03U maps now have ordinary witness/count proofs and complete destination vectors under Boolean variable complementation. Shared proofs cover arbitrary masks and signed ILPs, exact fields from conflict-shape statistics, a one-bit RHS/graph-witness equivalence, matching conditional fixed-row minima, the complete cardinality-only field frontier and its dense-payload minimum. The actual default never increases reference dense payload; the unit mode has both fields at most two bits for every source. The prefix choice can miss an existing better mask, retained as a positive control. Other matrices/codecs, strict-factor minima, sparse formats, machine runtime and full-grid closure remain open. [Proofs, cases and exact formulas](SUBSET_POLARITY.md).


## Checked mask and dense-format follow-up (2026-11-05)

The actual six subset-to-ILP adapters now use two checked polynomial greedy proposals. Ordinary witness/count maps, full actual-mask vectors and dominance over the prefix are proved for every proposal. Accepted one-bit masks attain fixed-row optima. Matching independent-set/clique-partition certificates have a Boolean checker equivalence, exact size spectra and constructive conditional mask optima; a positive 13-vertex greedy failure remains explicit. [Checked masks](CHECKED_MASKS.md).

Isolated OR counts give arbitrary-matrix dense Boolean ILP N/M/field/payload minima: exact (k,1,1,1,k+1), strict division (k+1,1,1,1,k+2), k>=2. Both ordinary witness codecs attain them. The actual edgeless-independent-set/threshold-one frontend has an all-n count bridge and attains exact coordinates at n>=2. Decision elimination has a separate constant-format minimum. NNZ, other graph regimes, sparse formats, machine runtime and full-grid closure remain open. [Bounds and proof](ILP_COUNT_BOUNDS.md). Shared arithmetic-CNF and remaining family semantic adapters take priority after this batch.

## Hamiltonian Path to Cycle

For the one-root format that retains the entire source graph and uses
fixed attachments, chain inputs force all root incidences. The registered
directed and undirected reductions attain the resulting size minima
and preserve exact counts. Cutting the root characterizes which source
paths any attachment mask preserves. This excludes strict multiplicity
on a positive source within the one-root retained-graph format, even
when the mask depends on the source. The written proof and exhaustive
small boundary replay are available. Lean integration and broader
encoding classes remain open. [Proof and scope](research/hamiltonian_path_attachment.md).

## Numeric digit ordering

For the mixed-radix SAT prototype, an adjacent-exchange rule minimizes
the scalar target. The two bit-width coordinates have a simultaneous
minimum among clause-first orders, and an unused variable gives a
polynomial-time way to attain it. The Partition anchor stays below
the maximum item when all clauses are nonempty. The proof applies to
the stated radix and slack layout and has a separate replay receipt.
[Proof and controls](research/mixed_radix/README.md).
