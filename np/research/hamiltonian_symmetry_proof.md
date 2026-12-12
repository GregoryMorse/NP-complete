# Hamiltonian symmetry, count recovery and retained vertices

Proof date: 2026-11-04. This closes typed count/tag proofs for the noncanonical position matrices and the ordinary undirected-to-directed bidirection map. It does not certify unrestricted reduction optimality or finish the k=50 grid. The seven corresponding Python registry count modes are now admitted with explicit source-computable factors and runtime reconstruction tags.

## Reusable normalization and cyclic coordinates

[InvolutionNormalization](../formal/NPFormal/InvolutionNormalization.lean) proves a generic equivalence `A <-> canonical(A) x Bool`. It requires an involutive flip and a canonical predicate that toggles under the flip. Both inverse maps are explicit; no finite search or aggregate count ratio is a premise. Fixed points violate the toggle condition. The empty domain is permitted and has an empty canonical/tag product.

[CyclicPositions](../formal/NPFormal/CyclicPositions.lean) proves structural modular shifts, their inverses, opposite coordinates and their interaction with the wraparound successor. No assignment enumeration is used by these maps. [TraversalSymmetry](../formal/NPFormal/TraversalSymmetry.lean) applies them to actual permutation traversals:

* Every unrooted traversal has a unique position k of vertex zero. Rotating by k gives a rooted traversal. The tag k reconstructs the original traversal by rotating back, giving a product with `Fin n`.
* Reversal preserves a traversal only with symmetric adjacency. For n>=3 it exchanges the two strict first/last neighbor orders, giving a rooted/canonical product with Bool, or `Fin 2`.
* Combining these products gives one reversal bit and one rotation index, encoded as `phase*n+k` in `Fin(2n)`.

Both source and canonical/tag inverse laws are proved. At n=2, reversal fixes a rooted two-cycle, so it is not a free two-phase action. An asymmetric directed triangle separately shows why symmetric adjacency is essential. Directed source orientations remain distinct even when the particular adjacency table is symmetric.

The matrix refinements share `PermutationMatrix.constrainedWitnesses`, `FiniteCNF.matrixToSAT` and `HamiltonianEncoding.sourceWitnesses`; the canonical H01 proofs now use the same helpers. The target predicate contains the actual emitted rows, with no inserted source-validity condition.

## Noncanonical position matrices

[HamiltonianVariants](../formal/NPFormal/HamiltonianVariants.lean) proves the ordinary SAT and prefix 3-CNF count contracts when undirected orientation clauses are omitted:

| Source convention | Root constraint | Target/source factor |
|---|---|---:|
| Directed; both source orientations retained | Present | 1 |
| Directed | Omitted | n |
| Canonical undirected; symmetric adjacency | Present | 2 |
| Canonical undirected | Omitted | 2n |

Directed cycles require n>=2 and undirected cycles n>=3. Below those thresholds the target is a zero-variable empty-clause CNF, the source and target counts are zero, and this family declares factor one. This avoids a zero divisor at n=0. Factors are source-computable and proved by witness products, rather than inferred from test counts.

Let P=n(n-1)/2, Q=n(n-1)-A for the directed nonloop arc count A, R=1 when the root unit is present and zero otherwise, and E=2n*max(n-3,0) for the prefix variant (zero for raw SAT). The exact destination vector is

```text
N = n^2 + E
M = 2n + 2nP + nQ + R + 3E
L = 2n^2 + 4nP + 2nQ + R + 6E.
```

`large_parameters`, `prefix_helpers`, `three_parameters`, `three_factor` and `recover_count` prove the vector, unchanged divisor through prefix compilation, and division recovery. The small branch has (N,M,L)=(0,1,0).

Compared with canonical H01 on the same source, omitting a directed root saves one clause/occurrence. Omitting undirected orientation saves O=(n-1)(n-2)/2 clauses and 2O occurrences; omitting its root saves one more of each. The variable count and prefix helper count stay equal. Thus the positive strict cases are smaller in these measures, rather than redundant larger counting variants. This is a comparison with the existing canonical matrix baseline, not a minimum over all SAT encodings.

## Native bidirection and its scoped vertex bound

[FiniteGraphCounts](../formal/NPFormal/FiniteGraphCounts.lean) proves that the directed nonloop arcs of a symmetric table are in bijection with its unordered edges times Bool. Complete finite enumerations identify this with the actual list counts, giving A=2m, including empty universes. Its generic finite-injection theorem proves n<=N whenever source vertices are retained injectively among N target vertices.

[BidirectedHamiltonian](../formal/NPFormal/BidirectedHamiltonian.lean) proves H04D's ordinary cycle/tag bijection and division by two. For n>=3 the target keeps n vertices and replaces m edges by 2m arcs. Every canonical undirected source cycle has exactly two rooted directed orientations. For n<3 the target is the empty directed graph, excluding the spurious two-cycle obtained by blindly bidirecting a single edge. The declared factor is two throughout, including zero-count branches.

The vertex bound is attained in the class with explicit injective source-vertex retention.

### Minimum arc support for strict same-label recovery

Fix the source labels and allow a candidate to delete arcs from the bidirected graph. Let $m_H$ count the source edges used by at least one Hamiltonian cycle. Every rooted candidate cycle is already a rooted cycle in the bidirected graph, whose count is twice the original count. For a positive source, strict integer recovery therefore forces divisor two. Equality of the finite counts forces equality of the rooted cycle inventories, so every retained candidate needs both directions of all $m_H$ usable edges.

The union of those arcs has exactly the original directed cycles. The identity on vertex orders is a witness bijection in both directions. This attains $2m_H$ arcs from a complete cycle inventory. Extracting the support can take exponential time. In the four-cycle with one diagonal, the support has eight arcs and the full bidirected graph has ten. Both have two rooted directed witnesses for the one canonical undirected witness.

In the more restrictive pair-local class, the output at an ordered pair depends only on the source adjacency bit at that pair. Each ordered pair of distinct vertices lies on a rooted Hamiltonian cycle of the complete graph, by placing the pair consecutively in a permutation and rotating it to the root. Count correctness on the complete graph then forces the local rule to keep every arc whenever its source bit is true. This gives the attained $(n,2m)$ vector for source-faithful, same-label pair-local maps. [Arc support](hamiltonian_edge_support/SupportedArcs.lean) / [Pair-local minimum](hamiltonian_edge_support/PairLocalBidirection.lean)

The audit checked 26 Lean declarations and all 1,100 simple undirected graphs through order five against the registered H04D map. It tested all 15,750 arc subsets at orders three and four, with 4,707 count-preserving cases, and checked 794 tagged witness round trips. Among the positive source graphs, 156 admit a smaller arc support. [Focused audit](../results/hamiltonian-arc-support-lean.json) / [Replay](hamiltonian_edge_support/verify.py)

The [decision and exact proofs](hamiltonian_edge_support/PAIR_LOCAL_CONTRACTS.md) use the same pair-local comparison class. Lean verifies the mask representation, both count contracts, the exact cutoff at order six and the minimum arc vector over the triangle menu. The Python census covers all candidate orientation masks through six vertices.

## Validation and boundaries

[SymmetryFixtures](../formal/SymmetryFixtures.lean) and [check_symmetry.py](../formal/check_symmetry.py) check 4,331 complete tiny involution/predicate profiles with 17,066 world comparisons and all 52 valid canonical/tag product witnesses. All 872 permutations through six vertices check rotation; 152 rooted cases check reversal and 870 cases check combined dihedral tags. Every canonical/tag product is covered. A fixed-point example has an aggregate factor-two count ratio but fails the toggle premise, and is explicitly rejected as an orbit certificate.

All 76 simple undirected graphs through four vertices check native bidirection. Every source and target function is tested: 16,610 and 16,604 valuations respectively. The thirteen source cycles in eleven positive profiles produce 26 target cycles; every source/tag pair and target inverse is checked. Empty/small graphs and both symmetry counterexamples are retained.

[HamiltonianVariantFixtures](../formal/HamiltonianVariantFixtures.lean) and [check_hamiltonian_variants.py](../formal/check_hamiltonian_variants.py) add 176 matrix profiles, 7,016 source valuations, 243,496 target assignment comparisons, all 300 source/tag products and all 300 target reconstructions across both encodings. Eighteen positive profiles have factor one; 24 positive strict profiles verify unequal counts and a smaller same-source target. Complete target assignment inventories cover 328 profiles; 24 four-vertex profiles use checked samples plus independently complete DPLL model enumeration. No exhaustive enumeration of all 2^24 prefix assignments is claimed. Cached boundary vectors preserve the same profile/assignment inventories and are independently checked against each actual emitted formula.

Six symmetry corruptions and six matrix-factor/tag corruptions must be rejected. [Shared graph case support](../formal/NPFormal/Testing/GraphCases.lean) keeps the old and new graph generators/encodings consistent. These tests support Python refinement; the mathematical witness/count laws hold at arbitrary sizes independently of the finite experiments.

## Runtime admission and reusable witness tags

`Reduction` now has optional `encode_tagged(source, tag)` and `decode_tagged(target)` maps. The shared `encode_with_tag`/`decode_with_tag` interface supplies the unit tag automatically for ordinary bijections, validates the source/target witnesses, and rejects noninteger or out-of-range tags. `audit_witnesses` checks every source/tag pair and both inverses whenever a codec is supplied. A correct total count cannot hide a duplicate encoder image, a wrong reconstruction tag or an incomplete codec. Existing uniform algorithms without explicit tags retain their separate count contracts.

Compositions with explicit stage codecs use mixed radix: a first-stage tag is the most significant coordinate. Encoding splits the integer tag into stage digits; decoding joins the recovered digits in reverse stage order. The generic Lean uniform-composition theorem already proves this product algebra. Finite runtime tests separately check the Python implementation; no proof of the Python interpreter or general routing program is claimed.

The new `test_hamiltonian_counting` suite checks all seven admitted entries over 221 complete small-graph/boundary profiles, all product witnesses, independent numerical tag conventions and same-source exact comparators. Twelve composed profiles check factors two and 2n at actual intermediate instances, both SAT widths and unit-tag stages. Six deliberately corrupted codecs/factors must fail even when total counts agree. Bad factor expressions, source types, direction tags, Boolean tags and missing codec directions are rejected. The Lean fixture checkers now compare their emitted images, reconstructions and factors directly with the registered Python codecs/programs.

The registry migration is idempotent. Full verification runs the seven family suites first and writes evidence from their actual test results, then runs the remaining tests including evidence-integrity checks. Every discovered test runs exactly once; scheduling and aggregate-result regressions reject omitted/duplicated tests and hidden failures. This avoids a second copy of the expensive family tests solely to refresh their source hashes.

## Remaining work and novelty

The six noncanonical H01 variants and H04D now have `constant_factor` Python registry records. The matrix entries use a whitelisted `hamiltonian_orbit` program, evaluated on the actual source graph at each route stage, with the explicit small-graph factor one. H04D retains factor two even on empty branches. The primitive set stays at 323: 298 bijective, 20 uniform-factor and five decision-only. This strengthens the available primitive contracts; the supported count-recovery square was already complete. The [H02 follow-up](hamiltonian_split_proof.md) now closes forced-path contraction, both ordinary witness inverses/counts and the matching simultaneous vertex/edge minimum in the uniform simple port-template class, with general edge accounting. Port-gadget refinement remains next.

Rotation, reversal, bidirection and finite-injection bounds are elementary established techniques. No mathematical novelty is claimed. This is formal closure and reusable engineering under RR006; comparisons to other formal libraries remain pending. Whole-grid optimality, remaining graph/arithmetic proofs, machine runtime and native solver refinements remain open.
