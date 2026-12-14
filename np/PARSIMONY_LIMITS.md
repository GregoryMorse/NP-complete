# Perfect parsimony, compression messages, and genuine obstructions

The component example does **not** establish that Hamiltonian reductions need a division parameter. Every admitted bijection through K=12 preserves the number of witnesses exactly, with no division or correction parameter. That includes H07's UHC->DHC orientation selector, Rubin's path->cycle construction and the new bit-aware TSP->SAT circuit.

## What the component example actually establishes

Replacing an interior component by one skeleton vertex intentionally forgets which internal path was chosen. Our example has two internal paths, hence two original spanning cycles, but one skeleton cycle. That particular unweighted replacement is not parsimonious. It is a property of this compression, not a nonexistence theorem for better gadgets.

There are three distinct designs:

- Keep enough internal choice structure to give a bijection between full witnesses. Ordinary parsimony needs no multiplicity parameter.
- Use a smaller weighted/interface representation whose entries count compatible internal completions. The total is a sum of products over compatible boundary states. This is a legitimate counting-solver decomposition, not automatically an ordinary unweighted parsimonious many-one reduction.
- Use a reduction with a proved constant factor. Dividing by that factor can recover a count, but this is a separate counting contract and does not pass the ordinary-parsimony gate.

There need not be a single global factor when extension counts depend on the boundary state or source witness. Nor are boundary counts free to compute: arbitrary component counting can itself be hard. The implemented message routine explicitly enumerates small component paths; it is not presented as a polynomial-time oracle for arbitrary components.

The earlier naive UHC->DHC construction had factor two. H07 removes that factor using a selector, showing exactly why a factor in one known construction is not evidence of impossibility. T01 instead represents a symmetric TSP tour by its edge set; every Boolean circuit output is functionally determined, again requiring no division.

## Some fixed witness conventions really do prevent parsimony

This is separate from the compression issue. Exact witness-count spectra can give unconditional obstructions, regardless of gadget ingenuity.

### Raw labeled three-coloring

For any nonempty graph, cyclically relabel the three colors. This partitions all proper labeled colorings into orbits of size three: no coloring of a nonempty vertex set is fixed by the cyclic shift. Therefore the count is divisible by three, including zero. The empty graph has one coloring. **No graph has exactly two proper labeled three-colorings.**

The SAT formula `(x OR y) AND (not x OR not y)` has exactly two full assignments. It follows immediately that no ordinary parsimonious reduction from all SAT instances to this raw labeled 3-coloring relation can exist. This does not rely on P!=NP or a failure to find a gadget.

Anchored/precolored coloring or an appropriate quotient changes the witness relation and can remove this obstruction. Such variants must be separate explicit nodes; they are not aliases of the raw count. The existing ranked `precoloring-extension-3` is relevant to that research route. The obstruction here is specifically for fixed three colors, not every variant with an input number of colors.

### Raw signed NAE-3-SAT

Complementing every Boolean variable complements every signed literal's truth value and preserves the not-all-equal predicate. With a nonempty declared variable universe this is a fixed-point-free involution, so every model count is even. The zero-variable empty instance has one model. A SAT clause `(x OR y)` has three full models, so SAT cannot reduce parsimoniously to this unanchored raw NAE relation either.

Fixing an anchor value or quotienting global complementation changes the relation. A decision reduction can still be straightforward; the raw counting obstruction remains until the relation/contract changes explicitly.

These examples occur among the first 50 ranked families. Familiar decision reductions can be easy while an all-pairs ordinary-parsimonious square under every raw counting convention is mathematically impossible. We keep the raw nodes and document the obstruction; this does not silently waive the user's gate or substitute an anchored node. [Finite sanity checks](tests/test_parsimony_obstructions.py) accompany the group-action arguments; they are not the proofs themselves.

## All 193 raw gaps in the selected fifty

The [audit receipt](results/atlas-routes-lean.json) has a `raw` section with
one entry per gap. For each excluded count it records the actual portable
source instance in `raw.probes[source][count]`. For each conditional barrier
it gives the SAT prefix as a sequence of executable registry IDs. Neither
kind of entry counts as an implemented reduction.

| Raw target | Incoming gaps | Evidence |
|---|---:|---|
| Three labeled colors | 49 | Each source admits exactly two witnesses on a recorded instance. Color rotation excludes two. |
| Signed NAE-3SAT | 48 | Each source admits exactly three witnesses. Global complement excludes three. |
| Positive NAE-3SAT | 48 | The same three-witness probes apply. Restricting signs and triple syntax preserves complement symmetry. |
| Variable number of labeled colors | 46 | An exact polynomial-time map would compute the number of SAT models in polynomial time. |
| Variable number of labeled colors from either NAE problem | 2 | Adaptive palette queries would compute the number of SAT models in polynomial time, even with the NAE factor of two. |

Under the original witness conventions **2,452 of 2,500 cases are closed**.
There are 2,307 implemented exact maps and 145 impossibility proofs.
The other 48 remain open. All 48 now have the stronger counting implication.
We classify a case by its strongest known obstruction, so the category with
only a P = NP implication currently has zero cases. Computing #SAT in FP
also implies P = NP by testing whether the result is positive. Each of the
193 gaps has a scaled route to the original target and an exact route to a
separately named normalized variant. Changing the witness convention does
not settle a raw question.

### Why the variable palette is different

One isolated vertex with k labeled colors has exactly k colorings. A
forbidden integer cannot settle this target. Instead, suppose there were a
polynomial-time exact map into raw variable-palette coloring. Consider a
SAT formula F with m models. Add a selector s and a free bit b. Guard
each original clause C by (¬s ∨ C). For each original variable and b add
(s ∨ ¬x). When s is false there is just one assignment. When s is true
there are 2m. This also handles unused variables, zero variables, empty
clauses and the empty conjunction.

For each of 46 sources, compose this padding with its registered exact SAT
prefix and the proposed raw coloring map. The graph must have 1 + 2m
colorings. In a palette of size k, reversing labels by c ↦ k − 1 − c
fixes at most one label. If the graph has an edge, no proper coloring is
fixed and consequently the count is even. The output must therefore be
edgeless. Its n vertices give kⁿ colorings, so read m as (kⁿ − 1)/2.
This is polynomial-time arithmetic under the declared input and witness
sizes. The promised answer has at most the original variable count plus
two bits. The obstruction applies to count preservation alone, even
without a supplied witness decoder.

For either NAE source, the registered raw SAT prefix has factor two. It
would yield a graph with 2(1 + 2m) colorings. The formula is unsatisfiable
exactly when the graph has two colorings. A graph has exactly two proper
labeled colorings precisely when k = 2 and it is nonempty, connected and
bipartite. For k ≥ 3 the cyclic shifts of any coloring on a nonempty
graph give at least three. Palettes of size zero or one and empty graphs
give at most one. At k = 2 each connected bipartite component gives
an independent binary choice. A graph traversal thus decides this test
in polynomial time. This establishes the conditional SAT decision
consequence even though the odd-count argument no longer applies.

### Recovering the full SAT count through the NAE factor

Suppose either raw NAE problem has a polynomial-time exact reduction to
unrestricted, unpinned, labeled Graph Coloring. Compose it with the
corresponding factor-two SAT prefix. Given a CNF with n variables and
unknown count m, we can compute m with at most n + 1 calls to this
composition. We only read the palette sizes. The reduction can choose
different graphs and palettes on every call.

1. Maintain `m = r + Mq` with `0 ≤ r < M` and q nonnegative. Start with
   `r = 0, M = 1`. If `M > 2^n`, return r.
2. Set `t = M − r ≥ 1`. Use a selector to choose either the original CNF
   or a fresh binary word strictly below t. Force all inactive variables to
   zero. For the word compare against t − 1, forbidding each first difference
   that would exceed the bound. The zero-bit word works for t = 1. This gives
   m + t models. Apply the previous dummy and free-bit padding to get
   `A = 1 + 2(m + t) = 1 + 2M(q + 1)`.
3. The output graph has 2A colorings. This is greater than two and congruent
   to two modulo four. Its vertex set is nonempty. Zero or one colors give
   at most one coloring. Two colors give zero or a power of two by the
   connected-component rule. Hence the reported palette size k is at least
   three. On any nonempty graph all k possible labels of a fixed vertex
   have equally many completions by label swaps. Thus k divides 2A.
4. Take d = k for odd k and d = k/2 otherwise. Then d divides A, is odd
   and is at least three. As `A ≡ 1 (mod 2M)`, d is coprime to 2M.
   The next digit of the unknown count is
   `z = q mod d = (−1 − (2M)⁻¹) mod d`. Update simultaneously to
   `r' = r + Mz` and `M' = Md`. Writing q as z plus a multiple of d
   proves the invariant and `0 ≤ r' < M'`. Repeat from step 1.

Every step at least doubles M. Before a query, t is at most 2^n, so the
binary comparison needs O(n) variables and O(n² + 1) literal occurrences.
Also k ≤ 2A ≤ 2 + 8·2^n. All arithmetic has polynomial bit cost, including
the modular inverse. This is a polynomial-time **adaptive counting argument**.
It assumes an exact map and supplies no algorithm for finding such a map.
The proof uses no witness decoder and no graph-coloring oracle.

For example, consider n = 3 and m = 6. With t = 1 we have A = 15.
A possible graph is one edge with six labels, giving 30 colorings.
Then d = 3 and z = 0, so the next t is 3. Now A = 19. An isolated
vertex with 38 labels gives d = 19, z = 2 and r' = 6. The new modulus
57 exceeds eight. These are possible outputs for the illustration.
The reconstruction works for every valid choice.

[RawCounts.lean](research/atlas/RawCounts.lean) checks the finite pairing
lemma, complement invariance for signed triples, evenness with a coloring
edge, palette divisibility, coprimality, the digit update given its modular
equation, and the final readout. [ColorObstruction.lean](formal/NPFormal/ColorObstruction.lean)
excludes a two-element witness space for three-coloring.
[Python](research/atlas/raw.py) enumerates the source probes and implements
padding, the exactly-two test and the adaptive readout. The
[tests](tests/test_route_portfolio.py) include every possible model count
through four variables, nontrivial divisors and multi-query transcripts.
The complete complexity implications
and executable correspondence are mathematical arguments with finite
checks. They are outside the current Lean statements.

## Formal transfer and heuristics are compatible

A witness bijection transports predicates exactly. What may grow is their representation and the cost of making useful deductions from partial information. This is an engineering/research question, not a reason to dismiss unfamiliar transferred patterns.

Pattern discovery, branching scores and check frequency can all be heuristic. A pattern can influence exhaustive branching without proving a new constraint. If it prunes assignments or learns clauses, the reason must be valid for the host formula. [The new structural SAT prototype](STRUCTURAL_SAT.md) separates these duties: module matching is certified once, periodic checks use a graph algorithm, and each resulting subtour clause has a checked certificate. Its model counts are preserved.


The [Lean core](formal/NPFormal/ColorObstruction.lean) now proves the raw three-coloring obstruction, including the explicit two-model XOR CNF and both empty/nonempty vertex cases. [All first-25 cell statuses](PARSIMONY.md) remain visible.
