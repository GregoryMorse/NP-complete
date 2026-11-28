# Retained OR4: complete scoped size minima

Snapshot: 2026-11-04. [Lean instance](../formal/NPFormal/OR4CoreBounds.lean), [generic retained cores](../formal/NPFormal/RetainedCores.lean), [minimal-core algebra](../formal/NPFormal/MinimalCores.lean), [verified finite minimizer](../formal/NPFormal/FiniteCores.lean).

The four source bits remain four independent target ports. There are h declared private Boolean coordinates, including unused coordinates. All clauses have width at most three. Count every full private assignment in each source fiber. These conditions distinguish this interface from isolated witness recoding.

| Contract | Matching construction (N,M,L) | Current Lean optimum |
|---|---|---|
| Decision | (5,2,6) | All coordinates closed, over every finite h |
| Exact | (5,4,10) | All coordinates and actual witness bijection closed |
| Uniform division q>1 | (6,4,10), q=2 | All coordinates and actual source/tag bijection closed |

The strict-division point is dominated by exact in these size coordinates and remains proof evidence. The bounds cover every helper count and every positive integer factor; strict attainment is at q=2, with no claim of this size at every prescribed factor. [Complete size theorem](../formal/NPFormal/OR4Occurrence.lean), [actual witness maps](../formal/NPFormal/OR4Witnesses.lean), [written precursor](../optimality/OR4_PROOF.md). Finite case checks remain independent evidence.

## Constraint-independent minimal cores and autarkies

`MinimalCores` takes a constraint type C, a world type W and a Boolean satisfaction relation. A minimal unsatisfiable list is unsatisfiable, and every strictly shorter sublist is satisfiable. Repeated constraints remain separate occurrences. An extraction theorem obtains such a sublist from every finite unsatisfiable list, without assuming a finite world domain or trusting a SAT answer.

The reusable autarky theorem takes an update on worlds and a predicate selecting retained constraints. If the update satisfies every removed constraint and preserves satisfied retained constraints, a model of the retained list extends to a model of the whole list. Consequently a minimal core cannot have a nonempty autarky or an always-satisfied row.

`FiniteCores` adds a complete finite world inventory and a proved SAT/UNSAT test. Deleting one occurrence at a time until no unsatisfiable deletion remains returns an inclusion-minimal unsatisfiable sublist. The proof connects one-deletion minimality to every proper sublist. It does not assert minimum cardinality. The executable minimizer is independent of CNF syntax and can later consume other proved satisfaction predicates.

Exhaustive Boolean world enumeration is exponential in h. This implementation is a finite proof utility, with no polynomial reduction-time or competitive core-extraction performance claim. Lower-bound proofs may use the generic existence theorem without executing this enumeration.

The inventory-completeness premise matters. For an inhabited world type, an incorrectly supplied empty inventory would misclassify even the empty conjunction. A separate test retains this counterexample. An actually empty world type is permitted; there the empty list is unsatisfiable and is a valid minimal core. The nonempty-core theorem explicitly assumes a nonempty world type.

## Signed-slot budget

Restrict the n retained inputs to zero, and extract a minimal unsatisfiable core. Assume every one-hot input has some extension, as every valid OR projection does. These weaker zero/one-hot conditions suffice for the following proof.

Every port occurs positively in the core: take a helper assignment extending its one-hot input and a core row falsified by that same assignment at zero. A literal that repairs the row must be the changed positive port. No core row contains a negative port, since such a row would always be satisfied at zero. Every active private variable occurs with both signs; a pure private variable would supply a forbidden autarky.

Let H be the number of active private variables in the core, and Lc its literal-occurrence count. The n positive ports and both signs of each of the H private variables occupy distinct slots. Lean proves

```text
n + 2H <= Lc <= k * Mc,
```

where k bounds the clause width and Mc is the core clause count. No normalization assumption is needed. Declared h and active H are separate parameters.

If k<n, some private variable must occur. Otherwise the zero-restricted rows are constants. An unsatisfiable constant row alone is an unsatisfiable singleton sublist, so minimality makes the core a singleton. Its slot/width budget contradicts n>k. Thus H>=1 and every valid decision projection has L>=n+2, at least two clauses and at least one declared helper. For retained OR4 at width three, this yields N>=5, M>=2, L>=6.

The two-clause splitter

```text
(x1 OR x2 OR !z) AND (z OR x3 OR x4)
```

attains all three bounds. Its fibers have sizes one or two, totaling 24 models versus the source's 15. Exact and uniform-two comparators have 15 and 30 models respectively. The decision splitter therefore has no constant divisor recovering every source fiber.

The same budget proves H<=2 in any at-most-three-clause minimal OR4 zero-core, regardless of declared h. `uniform_small_core` connects every positive uniform construction to the actual finite minimizer and this bound. The stronger monotone argument below closes the clause proof without the planned canonical small-core classification. Private-unit reconstruction and the two-world core bound then close the occurrence argument.

## Four clauses for every positive uniform factor

[MonotoneFibers](../formal/NPFormal/MonotoneFibers.lean) proves that inclusion and equal finite cardinality reflect membership, including inventories with duplicate worlds. Positive equal-size fibers nested in a common top fiber share every top witness. [UniformPorts](../formal/NPFormal/UniformPorts.lean) applies this to CNFs whose boundary literals are all positive: turning on ports only adds helper completions. Equal one-hot/top counts would give a common helper assignment for every one-hot input. A signed phase change on helpers connects this arbitrary fixed helper vector to the existing width obstruction. Thus a width-below-n positive-uniform interface rejecting zero needs a negative boundary literal. It is enough to check zero, the one-hot inputs and the all-true input.

A minimal zero-core has no negative ports, so it cannot be the entire uniform formula. If the whole OR4 formula had at most three clauses, its minimal core would have at most two. The signed-slot budget forces exactly two core clauses, one active helper and six core occurrences.

[OR4CoreGeometry](../formal/NPFormal/OR4CoreGeometry.lean) proves that these two core rows are true for every helper assignment whenever all but one source port are true. Each core row must use a helper; a boundary-only row would itself be an unsatisfiable singleton at zero. If one row failed with only port j false, all three other essential positive ports would have to occur in the other row. Together with that row's helper literal this would exceed width three. This argument handles raw repeated literals and does not require a canonical relabeling.

There is exactly one outside clause. The necessary negative boundary literal belongs there. Set just that port to false: the outside clause is true, both core clauses are true, and every declared helper assignment survives. Its count is therefore 2^h. Uniformity would require that full capacity at every nonzero source input, contradicted by the previously proved full-capacity width obstruction. Hence M>=4 for every positive integer q and every finite declared h.

`OR4CoreBounds.uniform_clause_minimum` combines these proofs with the actual finite core extraction. The exact and uniform-two four-clause constructions attain the bound. No enumeration, finite-helper cutoff or unfinished classification is a premise of this theorem.

## Ten occurrences for every positive uniform factor

[UnitElimination](../formal/NPFormal/UnitElimination.lean) now works over general variable types; the original finite-variable API uses the same implementation and proofs. Its generic `forcedEquiv` frees a coordinate forced by an arbitrary predicate, with both inverse maps and the original bit as a tag. [PrivateUnit](../formal/NPFormal/PrivateUnit.lean) applies this inside each retained-port fiber. Eliminating a private unit leaves ports fixed, doubles each fiber count and strictly decreases occurrences. Zero fibers remain zero. A boundary unit is impossible for an interface with at least two essential one-hot ports; the one-port case is retained as a counterexample to omitting that premise.

The exact unit parameter map is N'=N, M'=M-A, L'=L-B. A counts rows containing the satisfied unit literal. B sums each removed row's full length, plus every occurrence of the fixed variable in the other rows. `clause_partition` and `occurrence_partition` prove the subtraction-free equalities M'+A=M and L'+B=L, including repetitions and tautologies. `exact_width` proves that k' is the maximum of each retained row's length minus its fixed-variable occurrences, with maximum zero for no retained rows. Keeping the declared coordinate is a proof/reconstruction convention, not a smaller portfolio recommendation; deleting the freed coordinate is a separate exact-count projection interface.

[CoreCapacity](../formal/NPFormal/CoreCapacity.lean) proves a constraint-independent two-world bound: if every world agrees with one of two representatives on all rows simultaneously, a minimal unsatisfiable core has at most two rows. A rowwise choice of different representatives is insufficient; the four-world constraint masks `[10,12,7]` are an explicit minimal three-row counterexample. With at most one active private variable, zero-restricted CNFs have only two joint evaluation patterns even when arbitrarily many unused helpers are declared. Hence a core with at least three rows needs H>=2.

After private units are eliminated, every row has at least two occurrences. Five or more rows give L>=10 directly. In the remaining four-row formula the minimal zero-core is proper, so it has two or three rows. A two-row core needs at least six occurrences, and the two outside rows contribute at least four. A three-row core needs at least eight occurrences by n+2H, and its outside row contributes at least two. [LayoutCosts.sublist_slack](../formal/NPFormal/LayoutCosts.lean) proves this occurrence accounting generically for arbitrary nonnegative constraint costs and omitted list occurrences.

Strong induction on occurrences handles all private units: the residual stays in the same positive-uniform interface with factor 2q and a smaller occurrence count. `OR4Occurrence.uniform_occurrence_minimum` therefore proves L>=10 for every positive q and every declared h. Together with the variable and clause bounds, `exact_size_optimum` and `strict_size_optimum` close all coordinates simultaneously.

[OR4Witnesses](../formal/NPFormal/OR4Witnesses.lean) supplies the actual ordinary-target maps. In the exact target the private bit is uniquely x1 OR x2. The strict target uses the same rows and an unused second bit, which is its explicit source/tag coordinate. Both inverse laws are kernel checked and compared independently on every source and target assignment; count equality is not substituted for a witness bijection.

## Validation and counting boundaries

CoreFixtures compares 1,380 arbitrary-relation profiles, including zero worlds, repeated constraints, duplicate complete world inventories and the named four-world counterexample; 6,114 actual CNFs; and 1,365 nested-fiber profiles. The CNFs include all complete normalized formulas on at most two total variables, all raw single clauses through width three on four ports and zero/one/two helpers, all 12 two-core/360 three-core/24 four-core positive-port placements from minimal two-helper cores, all 577 normalized outside clauses with up to three fresh helpers, named exact/decision/division gadgets, unused helpers and raw multi-clause cases. These contribute 711,020 source/core/nested Boolean valuation comparisons. Every returned core is checked independently against all proper indexed sublists.

The tests include equal counts without inclusion, the zero-count boundary, and the exact positive OR4 clause at width four, where the strict width premise fails. All twelve two-core cases have full helper capacity at every single-zero-port input. The 322 outside clauses containing a negative port are independently checked for the corresponding full-capacity fiber. These test preconditions are not replaced by claims that every positive count ratio is a uniform factor.

OccurrenceFixtures adds 3,095 private-unit profiles and all 4,200 boundary fibers: 418 positive fibers with strict factor-two increase, 3,782 zero fibers, and all 1,082 product witnesses. Every target helper assignment and both inverse maps are checked. The 26,048 unit valuations include repeated literals, tautologies, contradictory/duplicate units, empty residual clauses, unused bits, exact/uniform OR4 instances and the zero-factor boundary. Another 112 source/exact/strict valuations check the actual ordinary codecs. Guard examples retain the one-port positive unit, the missing-unit count change 3 to 4, and a q=0 two-occurrence formula, for 26,170 new comparisons in this fixture.

Core extraction is used for lower-bound reasoning; it is not a count-preserving transformation of all source inputs. A separate pure-autarky example `(u OR v)` has three source models. Dropping its clause while retaining both variables gives four; forcing u=true maps those four residual assignments onto two models. The test verifies sound extension and the count difference, without asserting a bijection or uniform count factor.

These are formal closure and reuse results. Minimal cores, autarkies and pure-literal reasoning are established SAT techniques, covered in the recorded Handbook resource P39; no mathematical novelty is claimed for those ideas or finite inclusion/cardinality. Any engineering comparison belongs to RR006. The independent raw-template OR4 compiler class is now closed, with structural private allocation, exact emitted parameter sums, actual forward-compiler comparison and one global division bit. [Compiler proof and scope](or4_compiler_layout.md). The full k=50 grid, guarded isolated/recursive layouts, graph/arithmetic adapters, Pareto comparisons and machine-runtime refinement remain open.
