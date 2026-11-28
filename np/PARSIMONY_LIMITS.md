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

## Formal transfer and heuristics are compatible

A witness bijection transports predicates exactly. What may grow is their representation and the cost of making useful deductions from partial information. This is an engineering/research question, not a reason to dismiss unfamiliar transferred patterns.

Pattern discovery, branching scores and check frequency can all be heuristic. A pattern can influence exhaustive branching without proving a new constraint. If it prunes assignments or learns clauses, the reason must be valid for the host formula. [The new structural SAT prototype](STRUCTURAL_SAT.md) separates these duties: module matching is certified once, periodic checks use a graph algorithm, and each resulting subtour clause has a checked certificate. Its model counts are preserved.


The [Lean core](formal/NPFormal/ColorObstruction.lean) now proves the raw three-coloring obstruction, including the explicit two-model XOR CNF and both empty/nonempty vertex cases. [All first-25 cell statuses](PARSIMONY.md) remain visible.
