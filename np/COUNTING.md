# Counting taxonomy and parsimony rules

The [144-record inventory](COUNTING_INVENTORY.md) includes published #P-hard families, associated counts whose #P membership follows from explicit polynomial witness verification, tractable counts, and neighboring tasks. Each group is labeled. “#P problem” does not mean “#P-complete problem,” and an NP-complete decision language does not by itself identify a unique counting function.

## Membership and witness identity

To place a count in ordinary #P, specify a polynomially bounded, canonical finite witness encoding and a deterministic polynomial verifier. Count each mathematical witness once. Examples:

- Full declared SAT assignments, including unused variables.
- Matching edge sets, not arbitrary orders of their edges.
- Indexed item subsets, so equal-valued items remain distinct choices.
- Directed cycles modulo rotation; undirected cycles modulo rotation and reversal, with a polynomial canonical representative.
- Labeled colorings rather than color orbits, unless the latter have a separate canonical-verifier definition.
- NFA-accepted words versus accepting runs: distinct words can be verified deterministically by automaton reachability, whereas runs have a different, often much easier count.

Counting *optimal* objects is not automatically #P membership: testing that a cover is minimum or a SAT assignment is optimal generally introduces a harder optimality check. Counting witnesses meeting an explicit threshold is usually the appropriate #P relation. If the optimum is supplied, the relation counts objects attaining that value; validating that the supplied value is the true optimum is a separate obligation. Minimum s-t cuts are a special tractable-optimum case and should not be generalized to arbitrary optimality.

Arbitrary rational/negative/complex weights yield weighted sums rather than necessarily nonnegative integer counts. Projected model counting counts assignments with an existential completion and must not be silently asserted to be ordinary #P. Normalized probabilities and power indices are rational outputs; their raw numerators can be ordinary #P tasks. The inventory separates these cases.

## Reduction types stay distinct

| Type | Required relation | Passes the ordinary-parsimony gate? |
|---|---|---|
| Efficient witness bijection | Explicit encode/decode inverse maps; same count | Yes, after argument and finite counting/BVA checks. |
| Equal counts without audited maps | Count equality claimed, reconstruction not checked | Not yet; this project requires the stronger implementation contract. |
| Constant or instance-dependent factor | Target count = known factor times source count | No. |
| Nonuniform fibers | Extension count depends on source witness | No, unless a different count-aware representation supplies a proven bijection. |
| Metric/arithmetic reduction | Source count recovered by arithmetic from one target count | No. |
| Turing/interpolation reduction | Multiple adaptive/oracle counts and arithmetic | No. |
| Projected correctness | Existential auxiliary assignments project to source witnesses | No for ordinary full-target counting. |
| Decision equivalence | Source count is zero iff target count is zero | No. |
| Proved count obstruction | No target instance can realize a required count | **Blocks expansion** under the existing relation. |

For example, raw labeled three-colorings cannot realize a count of two: the order-three color permutation acts freely on every nonempty graph's colorings. An anchored/precolored variant may remove that obstruction, but it is a different node. No obstruction is counted as “parsimony done.” Changing node semantics requires an explicit project decision, not a silent workaround.

Exact #BIS and approximate #BIS are different complexity questions. Likewise, a counting-hard problem can have a decision version in P, such as perfect matching. Its #P-completeness under Turing/arithmetic reductions does not give a parsimonious SAT decision reduction to it.

## Counting hazards in deterministic SAT techniques

Entailed clause addition, tautology/duplicate deletion, and subsumption preserve full satisfying assignments over an unchanged universe. Unit assignment and equivalent-variable substitution can be bijective after recording forced values or equations. Full acyclic gate definitions give a unique auxiliary extension.

Pure-literal assignment, autarky deletion, general existential variable elimination, blocked/covered clause elimination, symmetry breaking, and one-direction extension definitions are not automatically count preserving. A solver can use them to find one solution correctly while losing other solutions. A stack that reconstructs **one** model is insufficient evidence for a #SAT counter.

The tests contain concrete examples:

| Transformation | Counts | What must be retained |
|---|---|---|
| Set x=true in `(x or y)` | 3 source models → 2 | The discarded branch and its extensions. |
| Delete the clause touched by that autarky, retain both variables | 3 → 4 | The original constraint and nonuniform solution fibers. |
| Existentially eliminate x from `(x or y)` | 3 → 2 projected y assignments | One x extension for y=false, two for y=true. |
| One-direction BVA on `(a or b) and (a or c)` | 5 → 6 | Auxiliary z has two values for one source assignment. |
| Add full definition `z iff (b and c)` to that BVA | 5 → 5 | Unique evaluation of z. |

The handbook's **look-ahead autarky resolvents** are another important case: Sections 5.4.2.3 and 14.13.2 describe satisfiability-preserving local clauses. They are not automatically entailed clauses and can remove models; they belong in the count-unsafe/default-review group, unlike ordinary logically implied conflict clauses.

## Primary counting sources

| Key | Source / scope | Audit limit |
|---|---|---|
| V79P | [Valiant, permanent (1979)](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/Valiant_permanent.pdf) | Arithmetic reduction type must be retained. |
| V79E | [Valiant, enumeration/reliability (1979)](https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/enumerate.pdf) | Individual counting definitions and reduction types still need locators. |
| CH96 | [Creignou–Hermann, generalized satisfiability counting (1996)](https://doi.org/10.1006/inco.1996.0016) | Affine versus non-affine language dichotomy; constants and exact language matter. |
| DR13 | [Dyer–Richerby, effective #CSP dichotomy (2013)](https://arxiv.org/abs/1003.3879) | Fixed finite constraint language; no blanket classification of arbitrary weighted extensions. |
| DG00 | [Dyer–Greenhill, graph homomorphisms](https://pages.cs.wisc.edu/~jyc/880/Dyer-Greenhill.pdf), with [corrigendum](https://pages.cs.wisc.edu/~jyc/880/Dyer-Greenhill-corrigendum.pdf) | Fixed target H determines the case; original and corrected proof must be considered together. |
| PB83 | [Provan–Ball, cuts and connectivity (1983)](https://doi.org/10.1137/0212053) | Reliability numerators, antichains, bipartite covers, minimum cuts; precise variant audit pending. |
| BW91 | [Brightwell–Winkler, linear extensions (1991)](https://doi.org/10.1145/103418.103441) | Count total orders respecting a poset, not poset representations. |
| JVW90 | [Jaeger–Vertigan–Welsh, Jones/Tutte complexity (1990)](https://doi.org/10.1017/S0305004100068936) | Exceptional evaluation points and signed/complex values require separate classification. |
| POWER09 | [Complexity of power-index comparison (2009)](https://doi.org/10.1016/j.tcs.2008.09.034) | Raw integer pivotal counts differ from normalized indices; paper explicitly distinguishes kinds of counting completeness. |
| EO08 | [Planar orientations study](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/EJC/Volume_15/PDF/v15i1r77.pdf) | Eulerian/alpha-orientation restrictions; not all orientation counts are equally hard. |
| H21 | [User-provided handbook](LOCAL_SOURCES.md), especially Ch25, printed pp993–1014 | Exact counting prioritized; Ch26 randomized approximation is separately recorded. |

This ledger does not upgrade every membership-only row to #P-hardness. Its next job is to attach exact primary theorem locators and reduction types to established named counting tasks, then audit candidate parsimonious constructions within the frozen square.
