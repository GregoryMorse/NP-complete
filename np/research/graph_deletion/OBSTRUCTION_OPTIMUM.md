# Helper-free optimality of graph-deletion obstruction clauses

Each inclusion-minimal obstruction gives a clause requiring at least one of its original slots to be deleted. Lean proves simultaneous minima for the number of clauses, total literal occurrences, and maximum width among all equivalent CNFs on those fixed slots, with any literal polarities and no auxiliary variables. The theorem applies to a finite antichain of distinct supports without repeated slots. Every Boolean mask must have the correct verdict. [Lower-bound theorem](DeletionObstructionOptimum.lean)

For an obstruction `S`, deleting exactly the slots outside `S` leaves an obstruction, so the equivalent CNF must reject that mask. Deleting any additional slot in `S` hits every obstruction by minimality. A clause that rejected the original mask must contain the positive literal of each such slot, because flipping only that slot makes the mask valid. The same clause cannot reject the mask for a different minimal support. Thus each support needs its own clause with at least its full length.

For original slot count `s` and obstruction antichain `A`, the optimal dimensions in this class are `N=s`, `C=|A|`, `L=Σ(S∈A)|S|`, and `K=max(S∈A)|S|`, with maximum width zero for an empty antichain. For a complete obstruction list, restriction and extension are both the identity on masks, so this optimum is parsimonious.

Run `python -m np.research.graph_deletion.verify_obstruction_optimum` to replay the signed clauses generated from the production cycle supports. The audit checked six Lean declarations and 168 entire Boolean solution sets against an independent graph oracle across the four deletion problems. Peak job memory was 914 MB. [Audit](../../results/graph-deletion-obstruction-optimum-lean.json)

The theorem assumes a correct obstruction antichain. The production enumerator's completeness and cutoff, optimality relative to a fixed budget, and encodings with auxiliary variables have separate obligations.
