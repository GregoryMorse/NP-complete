# NP problems, reductions, counting, and native solvers

**[Reduction Atlas and converter](atlas/README.md)** · Save [the standalone HTML page](../docs/atlas/index.html) and open it locally. Compare counting guarantees, inspect Lean evidence, import your own instances and export transformed instances or complete traces for the selected 50 problems.

Research snapshot: **2026-11-05**. This study grows out of [`../sat.py`](../sat.py).

**Current priority: [optimality proofs and gadget synthesis](OPTIMALITY.md) before further square expansion.** A bounded Gurobi backend and independent exact checker now certify small decision, bijective and uniform-factor projection gadgets. The whole 50-by-50 grid is not globally optimality-certified; [every cell has an explicit audit state](optimality_atlas.json). Local optima have named template scopes and a Lean handoff plan.

[Three-contract Boolean proofs](optimality/BOOLEAN_PROOFS.md) now cover signed exact-one and NAE gate interfaces, including all-helper constraint bounds, reference-factor sharing, explicit strict-count examples and nondominated recommendations. The [anchor/sign-cost finding](research/anchor_free_exact_one.md) records a candidate whole-transform improvement and why downstream positive encodings need a fuller cost vector.

**Current goal: close optimality and Lean proof obligations for the selected 50-problem framework.** The longer-term program covers all 900 source records, organized by family. The selected set contains 50 canonical relations, with 2,500 raw-recovery cells and 2,500 explicit normalized-exact cells. [Family program](FAMILIES.md), [Boolean expansion](BOOLEAN_FAMILY.md), [constraints](CONSTRAINT_FAMILY.md), [list/precoloring and graph maps](GRAPH_MAPS.md), [set/matching](SET_MATCHING.md), [graph deletion](GRAPH_DELETION.md), [clique partitions](CLIQUE_PARTITIONS.md), [long walks](LONG_WALKS.md), [portable counted cases](fixtures/). Rank-named implementation modules are compatibility imports. The graph-map relations have an explicit direction flag; undirected-only restrictions have separate construction obligations.
**The selected square has 50 relations; the contiguous ranked prefix is K=47.** Ranks 49, 51 and 52 are admitted ahead of the separate gates at 48 and 50. **K=47 is implemented:** [graph-deletion bridges](GRAPH_DELETION.md) complete ranks 44-47; [set/matching bridges](SET_MATCHING.md) close ranks 26-29; the K25 foundation retains its [construction proofs](K25.md), [first-25 audit](PARSIMONY.md) and [shared native solver API](lab.py). Raw counting and explicit normalized variants remain separate. See [STATUS.md](STATUS.md) for current verification.
The project makes sense as a growing, evidence-backed atlas and an executable laboratory. Its central objects are **precisely specified witness relations**, direct polynomial reductions, their exact size maps, and native solvers. Counting is a first-class contract.

The agreed collection scope is a serious bounded census of established named/published problems and variants. The [current census](CENSUS.md) contains 900 source records across six collections, with aliases and classification gaps explicit, plus 144 counting/adjacent tasks. Mutual polynomial reductions are guaranteed among NP-complete decision problems; that guarantee does not extend to arbitrary NP problems. Collection breadth does not imply that every variant has audited reductions or solvers.

Current catalog views: **[catalog.csv](catalog.csv) has all 900 source records**; [PROBLEMS.md](PROBLEMS.md) displays the 100 priorities followed by [800 additional entries](PROBLEMS.md#additional-established-source-entries); [ranked_catalog.csv](ranked_catalog.csv) is the separate 100-row implementation queue. [inventory.csv](inventory.csv) is the source-provenance view. These maintained files are not legacy catalogs. Unranked source records retain alias/classification audits rather than becoming square nodes automatically.

The original 899-record census is extended by one reviewed standard problem: [unary-time-bounded nondeterministic acceptance](BOUNDED_ACCEPTANCE.md). Its self-padded verifier encoding is a linked variant with explicit proof obligations.

## Study documents

- [All-arity OR recurrence](OR_RECURRENCE.md): near-linear counted 2-CNF forests, odd successors and construction-state frontiers.
- [General OR-k bounds and induction](OR_FAMILY.md): complete OR6 size minima, counted codecs and isolated whole-formula size maps.
- [Count-aware semantic gadget reversal](GADGET_UNFOLDING.md): bounded detection of nonoptimal/redundant gadgets, wider clauses, completion tags and assumptions.
- [Research results and novelty candidates](RESEARCH_RESULTS.md): precise claims, evidence, related work and remaining originality/proof gates.

- [Where every parsimonious reduction is](PARSIMONY.md): all 625 first-25 cells and all 900 inventory records have explicit statuses.
- [Compiled Lean core](formal/README.md): current source-hashed proof evidence, reviewed Apache-2.0 SAT reuse, ordinary witness/count and exact-size proofs, scoped lower bounds, and independent cross-language comparisons. [Current counts](STATUS.md).
- [Ranks 11-12 completed](SET_COVER.md): set cover, hitting set, duality, native solving and the 144-cell subsquare.

- [Clique partitions](CLIQUE_PARTITIONS.md) and [long paths/cycles](LONG_WALKS.md): exact unordered blocks, canonical variable lengths, size frontiers and native counting transfers.
- [Graph-deletion family](GRAPH_DELETION.md): exact gadgets, raw bounded-subset counts, native obstruction search and compact reverse encodings.
- [Completed ranks 6-10](CLASSIC.md): native solvers, direct witness bijections, signed arithmetic, indexed exact cover and all 100 grid cells.
- [Technique donor priorities](TRANSFER_PRIORITIES.md): primary literature, prior art, concrete experiments and competition milestones.
- [Lean priorities](LEAN_PLAN.md): semantic core, functional extensions and checked explanations first.

- [Ranked problem catalog](PROBLEMS.md): impact priorities, exact variants, witness conventions, and Karp's complete 21-problem crosswalk.
- [Reduction atlas](REDUCTIONS.md): explicit constructions, exact output counts, multiplicity, tradeoffs, and a literature queue.
- [Implemented Hamiltonian constructions](HAMILTONIAN.md): bijection arguments, exact formulas, cycle conventions and counterexamples.
- [Completed K=4 constructions](K4.md): SAT/3-SAT→undirected HC, a direct orientation selector for undirected→directed HC, proofs, native solving and transfer.
- [Complete parameter-formula ledger](REDUCTION_FORMULAS.md), [JSON](reduction_formulas.json): all 328 primitive variants, the 2,209 ranked cells and the 2,500 selected-family cells, with separate exact and count-recovery views; widths, bits, constants and multiplicities included. Composed closed forms live in routes.json.
- [Bit-aware TSP to SAT](TSP_SAT.md): edge-set witnesses and functional arithmetic preserve counts without division; both degree encodings and exact size formulas are recorded.
- [Native graph deductions inside SAT](STRUCTURAL_SAT.md): periodic certified checks, signed-renaming support, model-count tests and a small scheduling ablation.
- [Parsimony distinctions and limits](PARSIMONY_LIMITS.md): compression messages versus ordinary bijections, and genuine raw-count symmetry obstructions.
- [Sparse basis and composed routes](COMPOSITION.md), [route records](routes.json): reviewed parsimonious fallbacks, exact composed formulas and explicit cost comparisons.
- [Rubin paper audit](RUBIN_AUDIT.md): the local source is now read; published path-to-cycle gadget, reachability rules and counted component interfaces.
- [Technique-transfer ledger](TRANSFER_LEDGER.md): concrete tested mechanisms and directional audit slots for all 91 SAT techniques.
- [Parameters and bit encodings](PARAMETERS.md): all 100 ranked entries, including CNF width and TSP weight/budget widths.
- [Papers and sources](PAPERS.md): reading priorities, primary links, access/verification status, and questions to extract.
- [Examples and benchmarks](BENCHMARKS.md): textbooks, competitions, local canonical cases, exhaustive generators, and data provenance.
- [SAT solver targets](SOLVER_TARGETS.md) covers the competition baseline, everyday evaluation, and public challenge milestones.
- [Solver program](SOLVERS.md): native algorithms and experiments transferring ideas across domains.
- [Contracts and verification](DESIGN.md): witness semantics, Pareto comparisons, the growing square, tests, and future Lean boundaries.
- [Work ledger](STATUS.md): what is researched, derived, implemented, verified, or still open.
- [Broad problem inventory](NP_INVENTORY.md), [counting inventory](COUNTING_INVENTORY.md), and [bounded census](CENSUS.md): collection beyond the original ranked 100, with provenance and explicit source limits.
- [91 deterministic SAT techniques](SAT_TECHNIQUES.md), [verified local references](LOCAL_SOURCES.md), and [gadget-based technique transfer](TECHNIQUE_TRANSFER.md).

## Core rules

1. Use stable problem IDs and explicit encodings. Decision, search, counting, enumeration, and optimization are distinct interfaces.
2. A reduction must state its direction, exact variant, preconditions, witness decoder, and counting contract. An explicit efficiently computable witness bijection is stronger than mere equality of counts.
3. Record exact output vectors (variables, clauses, occurrences; vertices, edges; numeric bit lengths) separately from construction time and memory.
4. Retain the nondominated **known** constructions under explicit scenarios. Remove a certified worse construction such as 5n+4m when a compatible 4n+3m construction is available. Keep crossing/time-space/structural tradeoffs; output size is not solver runtime.
5. Maintain a sparse tested basis and explicit routes. K=25 now covers all 625 raw cells with exact counts or proved uniform-factor recovery, plus all 625 exact cells using separately named normalized coloring variants. Prefer scenario-relevant size frontiers; hop count is not cost. Global best-known efficiency and broad technique transfer remain separate audits.
6. Establish mathematical correctness arguments and then test exhaustively within stated finite bounds. Tests provide evidence, not an unrestricted proof.
7. Claim competitive performance only after reproducible comparisons with named versions on held-out instances.

## Starting point

The classic 21 are **Richard Karp's (1972)**; Valiant's 1979 counting papers belong beside them. The supplied DOI identifies **Frank Rubin, “A Search Procedure for Hamilton Paths and Circuits” (1974)**. Its ACM fetch still returns 403, but the exact five-page local PDF was found and audited. We now implement its universal-vertex path-to-cycle construction, adapt F7/F8/F9 in reference DFS, and retain counted single-path component messages. The §7 replacement diagrams require internal multiplicities for counting. See [the detailed audit](RUBIN_AUDIT.md) and [source ledger](PAPERS.md).

There is no promise that every natural witness convention admits parsimonious reductions from every other one. Unrestricted labeled colorings, for example, have a color-permutation symmetry that obstructs certain exact counts. Anchored variants can change the situation and must have separate IDs.

## Running the laboratory

The code uses Python's standard library and does not import `sat.py` or download benchmarks. Run from the repository root:

```powershell
python -m unittest discover -s np/tests -v
python -m np
python -m np --matrix 25
python -m np --gate 25
python -m np --routes 25 --recoverable
```

The demo exhibits a four-literal clause with 15 models: its decision-only encoding has 24 models, while its bijective encoding has 15. Consult [STATUS.md](STATUS.md) for the authoritative completion state.

`--gate 4` passes. SAT/3-SAT and directed/undirected HC have direct bijections in every ordered pair. H07 selects one orientation per undirected cycle; H04D remains the explicitly factor-two alternative. H06 emits physical undirected port gadgets directly. The native undirected solver uses edge include/exclude decisions and degree-two path forcing; directed solving uses predecessor/successor constraints. Both reject proper subtours. Additional H05 gives undirected HC→TSP. These are readable deterministic baselines with independent small-instance checks.

Implemented alternatives are listed in [reductions.json](reductions.json), each linked to its complete parameter map. Every audit checks the emitted target against both the recorded symbolic expressions and a separate arithmetic predictor. `python np/tools/verify_all.py` regenerates the [verification report](results/verification.json) with source hashes and test output. The laboratory and tests require only the standard library; source-collection scripts additionally use requests/BeautifulSoup, and local PDF inspection used pypdf/PyMuPDF.

There are 328 primitive variants, each with a named positive counting example; all 25 nonbijective variants also have strict count-increase and exact same-source comparison cases. The 50-relation family set has raw-recovery and explicit normalized-exact views; see [current verification](STATUS.md) for the tested snapshot. The contiguous ranked prefix now reaches K=47.

## Research status

This is an initial research pass, not a complete survey of every published reduction or a certificate of best-known size. Exact formula entries distinguish locally derived accounting from source-attributed results. Literature-only leads require construction-level review before implementation.

After the current K=50 proof milestone, the agreed [family hub-and-spoke architecture](HUBS.md) targets roughly 30-node subfamilies, reusable local squares and reviewed hub bridges. Existing routing is retained until that stage.


[Boolean ILP polarity](SUBSET_POLARITY.md) now has six counted direct adapters, complete switched-row field formulas, a proved cardinality-only Pareto frontier, conditional graph-mask optima and a unit-RHS mode with both fields at most two bits. The prefix can miss a better mask; unrestricted optimality remains open.


The [checked-mask follow-up](CHECKED_MASKS.md) adds proved improvements to the six subset-to-ILP adapters and optional matching graph certificates. [Isolated OR ILP count bounds](ILP_COUNT_BOUNDS.md) prove N/M/field/payload minima and the actual cardinality frontend bridge. These are scoped components; whole-grid optimality and full Lean closure remain open.

The [clausal ILP frontend](ILP_CNF.md) now recognizes exact single-clause rows before arithmetic, proves the supported raw/3-CNF branches in Lean, and retains the direct prefix-to-SAT width scenario. Mixed arithmetic refinement remains the next shared proof layer.

The shared arithmetic backend now uses a [joint full-adder cell](ARITHMETIC_CIRCUITS.md) with three fresh variables, ten clauses and thirty literal occurrences per cell. Its ordinary witness/count proofs and minimum-variable Pareto points for decision, exact and strict division contracts are proved in the retained five-port width-three template class. Whole-word wiring, mixed arithmetic refinement and larger encoding classes remain open.
