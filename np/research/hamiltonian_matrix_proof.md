# Hamiltonian position-matrix proof

Proof date: 2026-11-04. This closes the typed semantic/count/parameter proofs for the four canonical H01 variants: directed/undirected Hamiltonian cycles to SAT/3-CNF. It does not establish a smallest Hamiltonian encoding, the optional unrooted/noncanonical variants, a graph solver, or full k=50 closure.

## Witness convention and semantic proof

A traversal is a bijection from n positions to n labeled vertices. Directed cycles require n>=2 and fix vertex zero at position zero. Undirected cycles require n>=3, use the same root, and require the vertex at position one to be smaller than the vertex at position n-1. Smaller graphs emit a zero-variable CNF containing an empty clause, with no witnesses. The typed theorem permits any Boolean adjacency table; Python supplies loop-free tables, symmetric for undirected graphs. No asymmetric table is claimed to be an ordinary undirected graph.

[PermutationMatrix](../formal/NPFormal/PermutationMatrix.lean) proves that the actual pairwise exactly-one clauses characterize one true entry. The interleaved vertex-row/position-column clauses have the Python emitter's order. Matrices satisfying both axes are in bijection with permutations; both inverse laws include the unique empty permutation/matrix. A finite linear scan selects each position's vertex without enumerating matrices or permutations.

[FiniteCNF](../formal/NPFormal/FiniteCNF.lean) supplies variable reindexing, assignment inverse maps, signed substitution, and the ordinary typed CNF/SAT bridge. The coordinate is `vertex*n+position`, corresponding to Python's literal magnitude `vertex*n+position+1`. Every declared target bit is represented.

[HamiltonianMatrix](../formal/NPFormal/HamiltonianMatrix.lean) proves the remaining clauses. Forbidden off-diagonal arcs exclude precisely invalid consecutive vertices, including the last-to-first transition. The permutation and n>=2 premises ensure consecutive vertices differ. The root unit fixes position zero. For rooted permutations with n>=3, the orientation clauses are equivalent to the strict position-one/last-position comparison. `matrixWitnesses` decodes every satisfying full matrix and proves both inverse laws. Its target predicate consists only of emitted clauses, without a hidden source-validity test.

[HamiltonianEncoding](../formal/NPFormal/HamiltonianEncoding.lean) supplies `reduction`, the ordinary target witness bijection, the small-graph false branch, and `count_eq` for any complete duplicate-free finite source and target enumerations. `threeReduction` reuses the verified full-iff prefix compiler. This is composition of proofs; Python emits prefix clauses inline without dispatching through an intermediate SAT reduction.

## Exact parameter map

Let A be the number of directed nonloop arcs in the adjacency table:

```text
P = n(n-1)/2
Q = n(n-1)-A
O = 0 for directed; (n-1)(n-2)/2 for undirected
E = 0 for ordinary SAT; 2n max(n-3,0) for 3-CNF.

N = n^2 + E
M = 2n + 2nP + nQ + 1 + O + 3E
L = 2n^2 + 4nP + 2nQ + 1 + 2O + 6E.
```

For ordinary simple Python graphs, A is m for a digraph and 2m for an undirected graph. The raw clause width is at most n; the compiled width is at most three with every fresh ID in range. The small-graph branch has `(N,M,L)=(0,1,0)` in both variants. The empty permutation is not an accepted Hamiltonian cycle.

[FinitePairCounts](../formal/NPFormal/FinitePairCounts.lean) proves the pair recurrence/closed form and interval counts. [ClauseCosts](../formal/NPFormal/ClauseCosts.lean) gives generic additive length-weighted accounting, instantiated with clause weight one, literal weight k, or prefix-helper weight max(k-3,0). [HamiltonianBounds](../formal/NPFormal/HamiltonianBounds.lean) proves the orientation count, Q+A=n(n-1), the raw parameter vector, exact E, width and compiled destination parameters. These are exact construction-size laws; they imply no lower bound on alternative Hamiltonian encodings.

## Independent validation

[HamiltonianFixtures](../formal/HamiltonianFixtures.lean) and [check_hamiltonian.py](../formal/check_hamiltonian.py) check 531 matrices through n=3 and 88 graph profiles. The graph set exhausts all simple directed and undirected graphs through three vertices and adds the empty, complete and cycle graph on four vertices in each direction convention.

The checks cover all 3,508 source functions, including nonpermutations; 121,748 target assignment comparisons; and 116 valid codec comparisons. There are 164 target profiles with a complete Boolean assignment inventory. The twelve four-vertex target profiles use checked samples including all source-function matrices, canonical prefix extensions and single-bit changes. Separately, complete Python DPLL model enumeration is compared with the independent permutation-cycle oracle for every graph and both encodings. All target models are reconstructed, including four-vertex cases; complete enumeration of all 2^24 four-vertex prefix assignments is not claimed.

Twenty-one graph profiles have models and 67 have none. Six minimum-size shortcuts are checked. The complete two-vertex digraph has one directed cycle; the undirected single edge has none. The triangle has one canonical undirected cycle. The empty matrix has one permutation witness while the empty graph has no Hamiltonian witness. Six corrupted fixtures must be rejected: an accepted zero matrix, a wrong nonarc total, an omitted orientation clause, a wrong source encoder, a wrong rooted decoder, and an omitted empty-graph profile.

## Scope and next obligations

The [symmetry follow-up](hamiltonian_symmetry_proof.md) now closes reversal/rotation/dihedral products, typed noncanonical matrix counts and H04D bidirection, with their explicit adapters. The proved source-factor/tag contracts are now admitted into the Python registry. H02 forced-path contraction/counts, the full parameter vector and uniform-template simultaneous vertex/edge bound are now closed in the [split follow-up](hamiltonian_split_proof.md). Port gadgets remain next. Machine runtime, Python interpreter/implementation refinement, graph-size optimality, remaining graph/arithmetic coverage, Pareto review and solver-technique soundness remain separate.

The position matrix, pairwise exactly-one encoding and prefix gates are established constructions. No mathematical novelty or solver speedup is claimed. This is formal closure and reusable infrastructure under RR006; comparison with existing formal libraries remains pending.
