# Three-contract Boolean gadget program

Snapshot: 2026-10-28. [Portfolio](../results/optimality/boolean/index.json), [builder](../tools/run_boolean_optimality.py), [checker evidence](../results/optimality/verification.json). The current program has 178 profiles: 57 minimum-constraint results, 121 infeasibility results, and 145 profiles proved by transport or symmetry. Profiles are not new NP-problem nodes or new registered transformations. The atlas remains at 50 selected relations and makes no whole-grid global-optimality claim.

## Exact interfaces and objectives

The target catalogs are width-at-most-k CNF, signed exact-one triples, and signed NAE triples. The triple catalogs permit repeated and opposite literals, exactly as the existing native signed relations do. Repetitions remain three occurrences. These are not claims about positive-only triples or distinct-variable variants. The complete catalogs are closed under signed variable identification; that closure is necessary for the unrestricted-helper bounds below.

The first b bits are retained source ports. The next h bits are private. With a reference interface, the first private bit F is reserved and decoding is x_i = raw_i XOR F. In the anchored target F is explicitly fixed false in the witness domain; in the raw target it is free. The bit remains included in the variable count in both. A normalized target is a separately named relation; it is not a raw count alias.

Every false boundary has zero extensions. Decision requires positive fibers, exact requires fiber one, and uniform requires a declared constant positive fiber q. A decision promise does not assert actual nonparsimony: if a minimum gadget is already exact, one physical algorithm serves both requirements. Factor one aliases exact. Actual fibers, strict count increases and same-source exact comparators are recorded separately.

The primary cost coordinates are declared variables, constraints and occurrences. The portfolio additionally records distinct negative variables and negative occurrences, plus the measured size of the existing positive exact-one conversion. These structural features are not silently assumed irrelevant. Minimum-constraint certificates do not prove sign-cost or solver-runtime optima. See the [sign/anchor tradeoff](../research/anchor_free_exact_one.md).

## First complete local cost vectors

All statements retain the ports and the specified decoder. They cover every finite private-helper count where marked, not arbitrary encodings of the source problem.

| Source interface | Target | Option | Minimum vector (variables,constraints,occurrences) | Proof scope |
|---|---|---|---|---|
| z=a OR b | signed exact-one | decision and exact | (6,3,9) | Every helper count |
| z=a AND b | signed exact-one | decision and exact | (6,3,9) | Signed substitution of OR |
| z=a XOR b | signed exact-one | decision and exact | (6,3,9) | Every helper count |
| Each of these gates | signed exact-one | strict division, witnessed by q=2 | (7,3,9) | Every helper count; dominated by exact |
| OR / AND | anchored NAE | decision and exact | (4,3,9) | Every helper count |
| OR / AND | raw NAE with XOR-reference decoding | decision and q=2 | (4,3,9) | Every helper count |
| XOR | anchored NAE | decision and exact | (6,8,24) | Every helper count |
| XOR | raw NAE with XOR-reference decoding | decision and q=2 | (6,8,24) | Every helper count |

For the raw XOR-reference interfaces, exact fiber one is impossible because all fibers are even. This does not rule out arbitrary alternative codecs for a finite predicate. For the projection-only raw NAE interface, a non-complement-closed source predicate cannot be represented at all, regardless of helper count.

For signed exact-one, whole-template infeasibility with zero, one and two helpers establishes the three-helper minimum. At three helpers, every q=2,...,8 is also infeasible; larger q exceeds capacity. Adding one unused helper to the exact optimum gives q=2 at four helpers. The decision constraint lower bound applies to every counting subclass, establishing the strict-division vector. This larger division construction is a research reference, not a recommended replacement for the smaller exact gadget.

For anchored XOR-to-NAE, zero or one ordinary helper (one or two private bits including F) is impossible with any number of constraints. At two ordinary helpers the eight-constraint optimum is exact. The canonical-column argument below excludes seven constraints even with arbitrarily many helpers. Raw lifting gives the same physical gadget and factor two. Strict division within the anchored target requires another helper and is dominated by its exact counterpart.

The four-input clause has decision vector (5,2,6), exact vector (5,4,10), and a strict-division representative (6,4,10), q=2. The exact clause minimum is mechanically checked over all helper counts using the model-cube bound. [OR4_PROOF.md](OR4_PROOF.md) also gives the written unrestricted-helper uniform-factor and occurrence bounds; finite core-lemma tests support its case classification. The general uniform-factor clause theorem is now symbolically Lean proved; it is separate from automatically synthesized fixed-q certificates. The q=2 portfolio certificate independently proves its minimum at two helpers.

## Why a canonical witness matrix removes the helper bound

This follows the signed witness-column identification idea in Section 3 of Trevisan, Sorkin, Sudan and Williamson's [author manuscript](https://people.seas.harvard.edu/~madhusudan/papers/1996/gadgets-journ.pdf). The counting distinctions and exact integer cover checker here have their own arguments. No external code is used.

Let the source relation have s positive boundary assignments. For any decision gadget choose one valid completion per such assignment. Each variable is a column of s Boolean values. Two helper columns that are equal can be identified; complementary columns can be identified with a sign flip. A helper matching a boundary/reference column can be replaced by that signed literal. The full signed catalogs permit these substitutions. CNF tautologies/repetitions are normalized away without increasing cost; signed triples retain their occurrences.

The substituted formula keeps every chosen positive completion. Every model of the substituted formula expands to a model of the original formula, so no false boundary is introduced. Thus the operation preserves decision validity, though it may discard other models. **This is a decision lower-bound argument, not a count-preserving preprocessing rule.**

There are at most 2^(s-1) Boolean column pairs up to complementation. Keep the b boundary ports, and reserve F if anchored. Subtract the column classes already represented by those ports/F, then add one helper for each missing pair. This gives a computable finite bound. Include all missing columns to obtain one canonical chosen-witness matrix; any smaller decision gadget embeds into it, possibly with unused padding. Such padding preserves decision feasibility.

For the three-bit XOR relation, s=4. With anchored F, four of the eight column classes are already present. Four ordinary helpers plus F suffice: five private bits and eight total variables. Our actual upper-bound gadget uses only two ordinary helpers plus F. The [column checker](columns.py) proves the eight-constraint lower bound using the canonical model in 1,858 exact cover nodes on the recorded run. It does not assume the optimum uses the upper bound's helper count.

Once this decision lower bound matches an independently checked exact or uniform upper bound, the stronger contract's optimum follows by inclusion. This is why the same work serves multiple options. A lower bound proved only for a particular uniform q cannot be weakened to a decision lower bound over changing helper counts; the certificate tracks that counting scope explicitly.

## Witness choices and exact cover

The [representation checker](representation.py) chooses one completion per positive boundary for decision, or q completions for an exact/uniform relation. For a chosen set W, collect every constraint true on all of W. Their conjunction is the strongest eligible formula. If a forbidden model survives it, every weaker subset fails. If the formula admits too many models in a fixed-count fiber, future choices can only remove eligible constraints and add models, so that branch fails as well. This proves whole-template infeasibility, independent of constraint count, when enumeration completes.

For a surviving W, [cover.py](cover.py) chooses eligible constraints covering every forbidden assignment: false-source rows for decision, and every row outside W for fixed counts. It branches on a least-supported uncovered row and partitions solutions by the first selected constraint covering that row. Union and maximum-coverage bounds are integer lower bounds. The fixed-witness option alone proves only that witness choice; it becomes an unrestricted-helper result only through the checked canonical-column theorem.

The ordinary XOR-to-NAE subset search hit its node cap. Witness-choice/set-cover decomposition proved the same fixed-helper lower bound in 533 nodes; canonical columns proved the all-helper bound in 1,858 nodes. These are recorded search-node counts for different algorithms on this small interface, not a general solver performance claim.

## Reference phases and shared work

Every signed NAE constraint is invariant under complementing all its variables. With free F, complementation has no fixed point, preserves the decoded x, and exchanges F=0 with F=1. Hence, for every formula, raw fiber(x)=2*anchored fiber(x). This is an equivalence of feasible gadget classes, so their constraint lower bounds transport as well as correctness.

An anchored exact optimum therefore gives a raw uniform-two optimum using identical constraints. Anchored decision gives raw decision, and anchored uniform-q gives raw uniform-2q. Odd raw fibers are impossible whenever the source has a positive boundary. The verifier reconstructs each rule and checks its preconditions; it does not infer the factor from aggregate sample counts.

**A shared reference contributes its phase factor once.** Two composed OR gates with three input bits and their two functional output ports have eight normalized witnesses. Sharing one free F gives sixteen target witnesses, not thirty-two. The test suite checks this explicitly. Condition on F, compose unique private extensions, then count the two global phases.

## Proof transport and Pareto retention

- A decision lower bound transports to an exact/uniform candidate only if full fibers satisfy that stronger contract.
- Fixed capacity can make contracts equivalent, but that equivalence does not automatically persist when the helper count changes. Scope tags prevent that promotion.
- Signed boundary permutations/flips transport predicates, gadgets, lower bounds and counting fibers. AND is obtained from OR without another synthesis search.
- Every actual count-increasing profile has positive target counts greater than its source count and an explicit same-source exact comparator.
- Known frontiers compare compatible target witness domains and state their objective coordinates. Strict-division optima are retained as research profiles; recommendations omit them where an exact construction is no larger. Normalized and raw targets remain distinct.

The helper bounds also have two independent alternatives: sparse literal support for decision gadgets, and the CNF model-cube inequality #models >= 2^(N-M) for a satisfiable M-clause formula. They give additional exact exclusions and expose incorrect counting-scope transports in adversarial tests.

## Lean handoff and remaining work

The [Lean obligation ledger](../formal/OBLIGATIONS.md) now records proved signed substitution, canonical witness-column completeness, finite-cover soundness/completeness and exhaustive signed-triple catalogue reflection. Four concrete all-helper constraint lower bounds are derived in [GlobalExamples](../formal/NPFormal/GlobalExamples.lean): 3 constraints for exact-one OR and XOR, 3 for anchored NAE OR, and 8 for anchored NAE XOR. NAE XOR has a smaller exact dual certificate: 16 forbidden assignments and capacity two per eligible constraint. The earlier 1,858-node Python trace remains valid independent evidence.

The same decision lower bounds constrain exact and uniform-count gadgets with the same ports/relation. Count preservation remains a separate condition: signed-variable identification does not generally preserve fibers. The generic witness-choice exclusion engine and its catalogue bridge are now Lean-verified. Eight fixed-slot exclusions establish the exact-one OR/XOR and anchored NAE XOR helper lower bounds for every positive count contract. The exclusions share five catalogue proofs. Strict-division helper minima, further variable-fiber search, full Pareto bounds and the remaining templates still need Lean proofs. The Boolean kernel identities and whole-formula NAE phase normalization supply independent semantic/count facts; they do not establish arbitrary reductions globally optimal.

The new composition wave also proves arbitrary-width full-capacity OR obstructions and OR4 exact/strict helper bounds with matching constructions. Generic private-block witness/count gluing, a single shared phase and additive layout bounds are closed. The complete isolated OR4 exact/strict size minima are now Lean checked. The actual-clause signature bridge now also closes the isolated OR5 clause minimum and eight-occurrence bound, nine with a unit. Its final four-binary occurrence exclusion and full isolated OR5 simultaneous minimum are now Lean checked through prime-component and support-cut proofs. The complete retained-port OR4 decision/exact/strict size minima are closed, including occurrence bounds and ordinary witness maps. Concrete compiler/graph/arithmetic layout refinements remain open. [K=50 ledger](../K50_CLOSURE.md), [subsequent hub strategy](../HUBS.md).

## Retained-core formal closure (2026-11-04)

The retained-port OR4 decision minimum (5,2,6) is now Lean proved over all helper counts. A constraint-independent minimal-core/autarky engine and verified finite minimizer support the signed-slot budget n+2H<=L<=kM. Every three-clause minimal OR4 zero-core has at most two active helpers. The all-helper uniform four-clause minimum is also closed by monotone equal fibers and two-core full capacity. Private-unit reconstruction, exact parameter partitions, two-world core capacity and omitted-cost accounting now close the ten-occurrence minimum and both exact/strict full size vectors. Ordinary witness maps are proved; concrete layout transport remains open. [Statement, tests and counting boundaries](../research/retained_or4_cores.md).
