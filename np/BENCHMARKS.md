# Examples, exhaustive families, and challenge sources

Research began on 2026-10-27. Acquisition and verification status are recorded with each source. Local examples below are independently constructed and may be redistributed with this project. Preserve source attribution for imported datasets and respect each source's terms.

The [SAT solver targets](SOLVER_TARGETS.md) give the everyday evaluation split, scoring protocol, and public challenge milestones.

The user's full handbook and Knuth files are now verified in [LOCAL_SOURCES.md](LOCAL_SOURCES.md). Knuth's Fascicle 6, printed pp113–124, contains a “One hundred test cases” discovery section; adopted examples still need individual locators and independently constructed fixtures. Full books and answer keys are not redistributed.

## Portable counted case library

[fixtures/](fixtures/) stores reusable instances, independent expected counts, boundary categories, named roles and provenance. [The codec and loader](testing/fixtures.py) support round trips across implemented families. [Fixture tests](tests/test_fixture_library.py) check every valid case against native counts and independent oracles and reject the shared malformed encodings. [STATUS.md](STATUS.md) gives current totals.

Every primitive links a positive case; every genuinely nonbijective algorithm additionally links a strict count-increase case and an exact comparator on the same source. The separate minimal positive/negative roles test grid integration; they complement the larger family-specific exhaustive generators.

The [deletion cases](fixtures/deletions.json) add 41 examples for all four graph-deletion predicates: signed and zero bounds, empty graphs, triangles, even/odd cycles, DAGs, directed two-cycles, dense graphs, SCC/free choices, redundant deletions and nonuniform gadget fibers. [GRAPH_DELETION.md](GRAPH_DELETION.md) records their exact semantics and exhaustive scopes. These are correctness cases; imported competition challenges remain a separate acquisition and performance-validation task.

## External sources

| Source | Domains and level | How to use it / verification status |
|---|---|---|
| [Erickson, Algorithms](https://jeffe.cs.illinois.edu/teaching/algorithms/) | Canonical/challenging textbook problems: backtracking, subset DP, reductions | Chapter index and licensing inspected. Record chapter/exercise ID after checking the actual exercise; do not invent exercise numbers. |
| Garey–Johnson, *Computers and Intractability* | Broad catalog and canonical NP-completeness reductions | Licensed/physical-book reading queue; record problem codes/pages. Not downloaded here. |
| [SATLIB](https://www.cs.ubc.ca/~hoos/SATLIB/benchm.html) | DIMACS CNF, random and structured SAT/UNSAT | Official index inspected. Begin with small instances; source already referenced in `sat.py`. |
| [SAT Competition 2026](https://satcompetition.github.io/2026/) | Industrial and crafted challenge CNFs, solver descriptions | Official site inspected. Pin competition year, benchmark hash, solver version, track, proof requirements. |
| [Model Counting Competition 2026](https://mccompetition.org/2026/mc_description) | Exact, weighted, and projected model counting | Official description inspected. Preserve projection sets and weights; these are not interchangeable with plain #SAT. |
| [MaxSAT Evaluations](https://maxsat-evaluations.github.io/) | Weighted/partial MaxSAT, optimization challenges | Official overview inspected. Convert optimization to decision only with explicit bound and cost convention. |
| [PACE](https://pacechallenge.org/) | Native graph algorithms and parameterized challenges | Official site inspected. Select domain-specific track archives; do not claim a track exists for every catalog problem. |
| [MiniZinc Challenge](https://www.minizinc.org/challenge/) | Structured scheduling, packing, routing, finite CSP | Official overview inspected. Pair every model with its data; record FlatZinc/native compilation. |
| [CSPLib problem index](https://www.csplib.org/Problems/) | Structured constraint problems, references, models, data | Official index inspected. Useful families include quasigroups/Latin squares, scheduling, packing, and puzzles. |
| [OR-Library](https://people.brunel.ac.uk/~mastjjb/jeb/info.html) | Set cover/partition, knapsack, bin packing, Steiner, facility, assignment, job/flow shop | Maintainer's index inspected. Follow domain-specific file-format notes before writing adapters. |
| [TSPLIB95](https://www.iwr.uni-heidelberg.de/groups/comopt/software/TSPLIB95/) | TSP, ATSP, Hamiltonian cycle, routing | Original host timed out; [university-hosted historical mirror](https://vlsicad.eecs.umich.edu/BK/Slots/cache/www.iwr.uni-heidelberg.de/groups/comopt/software/TSPLIB95/) located. Original-file acquisition and checksums pending. |
| [DIMACS challenge hub](https://dimacs.rutgers.edu/programs/challenge/) | Classic clique/coloring/TSP-related benchmark discovery | Host timed out in this pass. Per-challenge data URLs/provenance still need checking. |
| [McKay's combinatorial graph data](https://users.cecs.anu.edu.au/~bdm/data/graphs.html) | Small graph collections, graph6/sparse6, structural families | Maintainer's index inspected. Prefer own labeled enumeration for initial testing; unlabeled representatives need relabeling tests. |
| [CSES Hamiltonian Flights](https://cses.fi/problemset/task/1690/) | Competition problem: directed spanning paths from fixed endpoints, count routes | Official statement inspected. Contest output is modulo 10⁹+7; compute exact counts for our small-oracle tests. Preserve possible parallel-flight semantics in the adapter. |
| [CSES Meet in the Middle](https://cses.fi/problemset/task/1628/) | Competition problem: count indexed subsets summing to a target | Official statement inspected. Good meet-in-the-middle/counting regression; equal values do not identify item positions. |
| [CSES Book Shop](https://cses.fi/problemset/task/1158/) | Competition problem: 0/1 knapsack optimization | Official statement inspected. Bounded capacities make pseudopolynomial DP effective; add a threshold for our decision interface. |
| [ICPC World Finals archive](https://icpc.global/worldfinals/problems) | Further competition discovery | Official landing page is JavaScript-only to this reader; individual relevant problem IDs/statements not yet verified. |

A contest's bounded input sizes do not establish asymptotic NP-hardness. Fixed 9×9 Sudoku is a finite family; generalized Sudoku has variable block size. Resource-constrained puzzles, optimality questions, consistency questions, and inference questions need different nodes.

## Legacy SATLIB dataset

The original `satcnf/` folder contained the [SATLIB uf20-91 archive](https://www.cs.ubc.ca/~hoos/SATLIB/Benchmarks/SAT/RND3SAT/uf20-91.tar.gz) and its 1,000 extracted DIMACS instances. All 1,000 CNFs matched the corresponding archive members byte for byte. Each instance is satisfiable and has 20 variables and 91 clauses. The upstream download and the local archive had identical SHA-256 checksums.

Archive SHA-256

`be2835295e8500bb28f0314eba70bd0deaff1250b187260f7b6d0772bdf111a5`

Download the archive again as needed and extract it under the ignored `np/data/downloads/uf20-91/` directory. This preserves reproducibility without committing the archive or its extracted copies.

## Local canonical examples

SAT examples are stored in [examples/sat.json](examples/sat.json) and checked by tests. Counts refer to the full declared variable universe.

| Example | Instance | Expected result / purpose |
|---|---|---|
| Empty conjunction | n=0, no clauses | One empty assignment, not UNSAT. |
| Explicit contradiction | n=0, one empty clause | Zero models. |
| All free | n=3, no clauses | Eight models; catches lost universe information. |
| Free declared holes | n=3, clause `(x₃)` | Four models. |
| Opposed units | `(x₁)∧(¬x₁)` | Zero models. |
| Tautology | n=2, `(x₁∨¬x₁)` | Four models. |
| Small clause | n=2, `(x₁∨x₂)` | Three models; naive occurrence-clique target has two witnesses. |
| Exactly one of two | `(x₁∨x₂)∧(¬x₁∨¬x₂)` | Two models. |
| Unique assignment | `(x₁)∧(¬x₂)∧(x₃)` | One model. |
| Nonparsimonious split | `(x₁∨x₂∨x₃∨x₄)` | Original 15; R02D 24; R02P 15. |
| Longer split | One positive clause on six variables | 63 source models; tests multiple auxiliary gates. |
| Repeated occurrence | n=2, `(x₁∨x₁∨x₁∨x₁)` | Two source models; raw-width accounting still matters. |

Native-domain examples and further challenge leads (implementation status is tracked in STATUS.md):

| Domain | Cases and expected semantics |
|---|---|
| Hamiltonian cycles | Undirected K₃: 1; C₄: 1; K₄: 3 edge-set cycles. Graphs of order<3 have no simple undirected cycle. Petersen graph is a canonical non-Hamiltonian challenge, but every imported representation needs provenance. |
| Hamiltonian paths | K₂ has one path modulo reversal, two ordered paths; distinguish endpoint constraints and directed orientations. |
| Clique/IS/VC | Empty graph, complete graph, isolated vertices, paths, stars, odd/even cycles; thresholds −1,0,1,v,v+1. |
| Coloring | Empty graph has one labeled coloring; one vertex has k; one edge has k(k−1); K₃ has six labeled 3-colorings but one orbit. |
| Exact cover | Empty universe/empty family has one solution; adding an indexed empty set doubles solutions if optional empty sets are allowed. Equal indexed sets are distinct choices. |
| Set cover / hitting set | Uncovered universe element and empty hitting constraint are no-instances; empty universe and unused selectable IDs test cardinality-count semantics. |
| Subset sum | Items `[1,2,3]`, T=3: two subsets; `[1,1]`, T=1: two indexed subsets; zero-valued items double counts. |
| Partition | `[1,1]`: one unordered equal bipartition, two labeled-side assignments. Odd total is impossible. |
| Knapsack | Zero capacity, zero weight/profit items, repeated indexed items, optimum exactly equal to target, targets above total achievable profit. |
| TSP/Steiner | Disconnected original graph, zero/multiple optimal tours, equal-weight edges, empty/singleton terminal set; normalize tree/tour witnesses explicitly. |
| Scheduling | Zero jobs, identical jobs with distinct IDs, tight deadlines, unused machines, tied optimal orders, and idle-time redundancy. |

## Exhaustive families and explicit bounds

**Executed now:**

- All normalized clause-set formulas for n=0,1,2. A clause chooses absent/positive/negative for every variable, so there are `3ⁿ` non-tautological clauses including the empty clause and `2^(3ⁿ)` formulas. Total: `2+8+512=522`.
- All `21²=441` ordered two-clause formulas using the 21 raw clauses of width 0..2 over literals ±1,±2. Includes duplicates and tautologies.
- All `1+4+16+64+256+1024=1365` raw single clauses of width 0..5 over ±1,±2. Both R02 variants are audited per witness, with exact target counts.
- 200 seeded solver tests with n≤8, up to 11 clauses and width≤6; these are **randomized samples with a fixed seed**, not exhaustive coverage.
- All 256 subsets of the eight full-width clauses on three variables, each with its ordinary, one-unused-variable, and explicit-empty-clause variant: 768 boundary variants. The ordinary counts are exactly `8 - number_of_selected_clauses`.
- All 3,304 normalized three-variable formulas with at most three clauses. These include empty, unit, binary, and ternary clauses; they are not the entire 134-million-formula universe.
- The first prefix-gadget transfer truth tables and all 243 target partial contexts, plus count-changing autarky/pure-literal/BVE/BVA regression cases.
- Selected longer/shared-variable chains, unused universes, empty formulas/clauses, exact-size tests, and limited differential comparisons to an isolated definition from `sat.py`.

**Executed graph/TSP families** (generators and independent oracles in [test_hamiltonian.py](tests/test_hamiltonian.py), [test_tsp.py](tests/test_tsp.py), [test_graph_transfer.py](tests/test_graph_transfer.py)):

- All 4,166 digraphs through v=4 and all 1,100 undirected graphs through v=5: native cycle enumeration versus permutations; H02 in the forward graph direction, factor-two H04D in reverse, H05 to TSP, and H01/H01-3 as bounded in the evidence report.
- H03/H03D: all 522 normalized formulas through n=2; all 3,304 normalized n=3 formulas with at most three clauses; all 256 full-width three-variable clause subsets with free-variable/empty-clause variants; all 341 raw single clauses through width four on two variables; selected longer clauses.
- Proper-subtour and row-entry partial states, including all 729 arc contexts on the complete directed triangle. Explicit failed connectorless gadget (3 source models, 5 target cycles) remains a regression.
- All 64 assignments of two-bit weights to a three-vertex complete graph, at all 16 four-bit budgets; zero/max weights and width/budget overflow validation.
- K=4: H06/H06D use the same exhaustive SAT boundary families; H07 and native UHC solving compare with permutations on all 33,868 undirected graphs through v=6. Petersen, nonzero-anchor and relabeling cases supplement that family. All 729 K4 edge contexts are traced through disjoint selector/arc states. [Generators and proof notes](K4.md).
- Rubin adaptations: native paths and universal-vertex target cycles on 5,266 source graphs (all digraphs through v=4 and U graphs through v=5); the same cycle family checks F7/F8/F9-enabled reference DFS. Tarjan cuts are checked by vertex deletion. Counted separator examples give 2 original cycles versus 1 skeleton cycle, and 4 when two components have multiplicity 2.
- Generic composition: full endpoint counting in graph-domain examples; reviewed TSP fallbacks counted independently only at the explicit small bounds in tests/test_routing.py. Larger TSP examples check exact formulas and individual inverse maps, inheriting primitive proofs; they are not described as exhaustive final enumeration.
- T01: 1,024 three-vertex weight/budget cases for both targets; 384 four-vertex binary-weight/budget cases; both degree forms, connectivity through six vertices, explicit disconnected triangles, 128-bit encoding/inverse checks and exact formula checks.
- Structural SAT: 1,200 path-closure reasons tested against all 60 K6 tours; complete model sets checked at intervals 1/8/32 and after signed renaming/reordering plus one free host variable. A degree-only false-positive module is rejected. [Toy ablation](results/structural_benchmark.json) is one instance, not a held-out benchmark campaign.

**Remaining planned families:**

- Additional thresholds and vertex relabelings on the already enumerated graph families.
- Every ordered list of at most six items from {0,1,2,3} and all targets 0..sum+1. Do not merge equal-value positions.
- Indexed set families with universe≤3 and ≤3 set IDs, including empty/equal sets; all cardinality thresholds. Exact family counts will be emitted by the generator before the run.
- Gadget truth tables: every boundary assignment **and boundary connectivity state**, enumerating internal completions. Hamiltonian gadgets require checking traversal permutations and accidental exits, not just local degree constraints.
- Weighted/parameterized tests are separate runs; bounds apply to both source and generated target. A tiny source can generate a target too large for exhaustive enumeration.

Do not describe v=3 full CNF clause-set enumeration as “small”: it already has `2²⁷=134,217,728` formulas. Choose a tractable restricted family, and report the restriction.

## Provenance manifest for imported instances

Before accepting external data, record:

```json
{
  "id": "stable-domain-instance-id",
  "problem_id": "exact-variant-id",
  "source_url": "primary-file-or-task-url",
  "source_year_or_version": "pinned version",
  "retrieved_at": "YYYY-MM-DD",
  "sha256": "hash of exact downloaded bytes",
  "license_or_terms_url": "source terms or explicitly unknown",
  "parser_version": "version/hash",
  "raw_size": {},
  "normalized_size": {},
  "witness_convention": "full specification ID",
  "expected": {"decision": null, "count": null, "optimum": null},
  "expected_evidence": "certificate, independent oracle, or source claim",
  "split": "development or held-out"
}
```

Do not invent hashes, counts, proof statuses, or licenses. Keep downloaded bytes immutable, validate parser boundaries and headers, and record normalizations separately. Large archives remain outside ordinary source control; tiny counterexamples are checked in with generators and a provenance record.


## Ranks 6-10 fixtures and donor experiments

The generators in [test_classic.py](tests/test_classic.py) provide signed coefficient/RHS boundaries, all graphs through four vertices with thresholds outside the feasible range, all small indexed set systems including empty/equal rows, normalized SAT gadget counts and all 100 grid cells at constant boundaries. The standard seven-element Algorithm X example is included, with free-empty-row and duplicate-row count variants. These are correctness fixtures, not challenge benchmarks.

For literature examples, start with [Knuth's exact-cover paper](https://arxiv.org/abs/cs/0011047), [Prosser's clique study](https://www.mdpi.com/1999-4893/5/4/545), [Regin's matching example](https://cdn.aaai.org/AAAI/1994/AAAI94-055.pdf) and the already indexed textbooks. [SAT Competition 2026](https://satcompetition.github.io/2026/) supplies official benchmark access/results; its archive has not been downloaded here. MIPLIB instances in the cut-conflict paper are general MIP: only explicitly binary subinstances fit BinaryILP, and LP objectives/bases are not its witnesses.

[benchmark_linear.py](tools/benchmark_linear.py) reproduces a tiny scheduling ablation; [results](results/linear_benchmark.json) include source hashes and full model-set equality checks. This measures a supplied module, not hidden-pattern discovery.

## Partition and walk boundary cases

[graph_structure.json](fixtures/graph_structure.json) adds 58 reusable cases, including named three-free-variable SAT fixtures for the sparse matching reduction. Canonical counts include four K3 partitions at two blocks, five at three blocks, 34 nonempty K4 paths, and seven K4 cycles across lengths three and four. Negative/large bounds, forced singleton blocks, disconnected components, empty graphs, orientation and malformed schemas are explicit. The dedicated [partition](tests/test_partitions.py) and [walk](tests/test_walks.py) generators give the exact exhaustive scopes; imported competition instances remain a separate acquisition task.
