# Paired coverage and private domination blocks

These opt-in suffixes start from a fixed bijective SAT or 3SAT prefix. They
work on arbitrary clause widths. The registry continues to describe the
original paths, including the graph detour for Set Cover and Hitting Set.
The [receipt](../../results/paired-cover-lean.json) identifies the registered
paths whose suffixes can be replaced. It records 42 Set Cover, 41 Hitting Set
and 49 Dominating Set pairs. No comparison changes the prefix.

```python
from np.model import CNF
from np.reductions import encode_with_tag, decode_with_tag
from np.research.paired_cover.routes import build, COVER, DOM

p = CNF(2, ((1, 2),))
exact = build(p, COVER)
tagged = build(p, DOM, contract='strict_division')
y = encode_with_tag(tagged, (True, False), 1)
assert decode_with_tag(tagged, y) == ((True, False), 1)
```

[through_prefix](routes.py) takes an existing bijective reduction to CNF.
For an entry in the receipt, construct it with
`np.routing.build_path(row['source'], row['prefix'], instance)`.
The suffixes remove tautologies, duplicate literals, duplicate clauses and
strict supersets of other clauses using the [shared clause proof](../maxsat/ClauseFrontier.lean).
Write n for declared variables, m for surviving clauses and L for surviving
literal occurrences. An empty clause leaves a single empty test.

## SAT to Set Cover and Hitting Set

Let d be zero for exact or decision and one for strict division. Add d
independent Boolean variables and put N = n + d. The 2N selectable slots
are negative literals followed by positive literals. An obligation requires
at least one of its listed slots. Include each surviving clause, then a
pair of opposite signs for each variable. Remove a pair if a unit clause
already enforces it. The empty clause subsumes everything.

For a nonempty-clause tape with u distinct variables occurring in unit
clauses, put g = N − u. This also applies to an empty formula with u = 0.
If an empty clause occurs, put g = 0. Opposite unit clauses for one variable
remove its pair just once.

| Endpoint | Universe | Indexed sets | Incidences | Budget | Witness bits |
| --- | ---: | ---: | ---: | ---: | ---: |
| Set Cover | m + g | 2N | L + 2g | N | 2N |
| Hitting Set | 2N | m + g | L + 2g | N | 2N |

The two endpoints transpose one matrix. Keeping indexed slots preserves
free choices even when two sets are equal. Every successful selection must
hit all N pairs, either directly or via a unit. The budget forces exactly
one selection in each pair. Reading the positive half gives the assignment.
The last variable in strict mode is a single tag for the entire input.
[Witness maps](PairedCover.lean) · [Physical incidence counts](CoverCosts.lean).

A single clause (x ∨ y ∨ z) gives 6 sets, 4 elements and 9 incidences.
The registered compact graph route gives 13 sets, 7 elements and 22
incidences. Both have seven solutions.

### What the minimum allows

* **Before the budget**, allow any replacement incidence matrix over the
  same labelled slots that agrees on every selection. The antichain of
  minimal supports simultaneously minimizes the number of obligations,
  incidences, largest obligation and every sum of nonnegative nondecreasing
  functions of obligation size. A selection containing everything outside
  a support detects whether a competitor includes a subtest of that support.
  The proof works in both orientations of the matrix.
* **Within the budget**, it suffices to find a selection for each surviving
  requirement that misses only that requirement. For every member of that
  requirement there must be a successful repair that adds only that member,
  possibly dropping other slots. A competitor must fail some test on this
  selection. That test must contain every possible repair slot. Different
  requirements force distinct tests. [Lower bounds](CoverMinimum.lean).
* If all occurrences of each surviving variable have one polarity, the
  repairs always exist. For a clause, start with the signs satisfying all
  literals, then flip every variable in the clause. For a surviving pair,
  leave both slots empty and use the common polarity elsewhere. Either
  slot repairs that hole. [Unate proof](PairFailures.lean).

These bounds fix the choice coordinates, including the one added binary
choice in strict mode, and the budget. A decision use of this interface
preserves the full choice predicate. Arbitrary equisatisfiable systems,
different codes or different tag schemes lie outside the comparison.

For example, (x ∨ y) ∧ (x ∨ ¬y) reduces to x. The two paired matrices have
identical successful selections of size at most two. The first uses four
obligations and eight incidences, the second two obligations and three
incidences. Selecting ¬x, ¬y and y distinguishes their predicates before
the budget. This is a genuine gap for the unrestricted budgeted claim.

### Beyond single-slot repairs

The repair criterion misses some optimal matrices. For example, take
(¬x ∨ ¬z) ∧ (¬x ∨ ¬y) ∧ (x ∨ y). Number the slots ¬x, ¬y, ¬z, x, y, z
from bit zero through bit five. The successful masks are 14, 21 and 49.
For the first clause, the only selection of size at most three that misses
only that obligation is mask 42. Adding ¬x cannot repair it, even with
arbitrary deletions. Every solution needs ¬z or y and both are absent.

The six rejected selections 7, 13, 19, 22, 28 and 42 certify the minimum.
Every pair has a union containing a successful selection. A single
obligation cannot reject both members of such a pair, since it would
also reject that successful subset. At least six tests are necessary.
No singleton test can accept all three solutions. Thus the minima are
six obligations, twelve incidences and maximum test size two.
[General packing lemma](CoverPacking.lean) · [Lean counterexample](PackingExample.lean).

There is a second general lower bound. Let a formula have an isolated
satisfying assignment, meaning that every single bit flip breaks it.
Suppose also that each variable can be true in some model and false
in another. **Every equivalent coverage matrix on the paired slots at
budget n needs at least 2n obligations and 4n incidences.**

Remove one of the n selected slots of the isolated assignment. The smaller
selection must miss a test. That test has another possible member, since
no slot is forced. Add the alternative member. If it belongs to another
variable, one variable is still unrepresented. Otherwise the replacement
is a forbidden one-bit flip. A second test must therefore have failed
on removal of the original slot. Each failed test met the original
selection in exactly the removed slot, so these charges are disjoint.
Every test has at least two members.

The implication cycle x₁ → x₂ → … → xₙ → x₁ attains both bounds and
maximum test size two for every n ≥ 2. Its two assignments are all false
and all true. [Lower bound](IsolatedAssignment.lean) · [Attainment](CycleMinimum.lean).
The free tag adds a one-bit neighbor. The next argument handles that case.

### Independent components

The opt-in compiler works on the budgeted predicate. For example, resolving
(x ∨ y) ∧ (x ∨ ¬y) to x halves the obligation count. The choice of y must
still be recorded. This example has two satisfying assignments.

```python
from np.model import CNF
from np.research.paired_cover.routes import build, HITTING
from np.reductions import recover_count
from np.set_cover import count

p = CNF(2, ((1, 2), (1, -2)))
exact = build(p, HITTING, componentwise=True)
strict = build(p, HITTING, componentwise=True, contract="strict_division")
assert (len(exact.target.sets), exact.target.size.incidences) == (2, 3)
assert (len(strict.target.sets), strict.target.size.incidences) == (3, 5)
assert count(exact.target) == recover_count(strict, count(strict.target)) == 2
```

[IndependentBlocks.lean](IndependentBlocks.lean) proves a separation result.
Assume two disjoint components both have solutions and every successful
selection exhausts its local budget. The latter holds for paired SAT
choices. Consider **any** matrix representing the product on the same
labelled slots with only the sum of the budgets enforced. Fix one solution
on each side and form two projections.

* Pin the right solution. Discard tests it hits and remove right slots
  from all remaining tests. The result represents the left predicate.
* Pin the left solution and do the same for the right predicate.

The two reference solutions together must hit every test. Thus no test
can survive in both projections. If a test has a left entries and b right
entries, the projections drop at least min(a,b) incidences in total.
Recombination respects the global budget. Any side receiving less than
its own budget must fail, so neither side can take extra slots.

This argument preserves the tradeoff between costs. Every competitor is
weakly dominated by a separated system in test count, incidences, maximum
width and sums of nonnegative nondecreasing charges by test size. It also
proves that **every incidence optimum is separated**. The excess over
the independent incidence minima is at least the sum of min(a,b) over
the tests. The bound can be tight. For x fixed true and y = z, add ¬x
to one implication test. The three obligatory choices leave no budget to
use ¬x. The incidence count goes from nine to ten.

For live components the optimal vectors combine by adding test counts and
incidences and taking the maximum width. Filter for nondominated vectors
after combining. If any component has no solution, one empty test with
zero incidences is optimal for the entire product. This exception matters
even when the input contains no explicit empty clause.

[FreePair.lean](FreePair.lean) specializes the product to an independent
tag. For a nonempty predicate the minimum row count increases by one,
the minimum incidence count by two, and minimum width becomes max(2, w).
For an implication cycle these give 2n + 1 tests and 4n + 2 incidences.
The tagged minimum fixes the two tag slots and the full selection predicate.
It leaves other ways to obtain a uniform multiplicity open.

### Compiling the complete small tables

The [Python generator](local_tables.py) enumerates clause antichains
and selects one candidate per truth table. Lean checks the chosen systems
against all competing incidence matrices on the same paired slots. The
search space of the generator does not restrict those competitors.

| Variables | Functions | Repair proof | Isolated solution proof |
| ---: | ---: | ---: | ---: |
| 0 | 2 | 2 | 0 |
| 1 | 4 | 4 | 0 |
| 2 | 16 | 16 | 0 |
| 3 | 256 | 228 | 28 |

[LocalCertificates.lean](LocalCertificates.lean) checks that each pair is
enforced, that the selected truth table is correct, and that each matrix
attains all three minima. The generated theorem `Small.complete` covers
arbitrary CNFs with at most three declared variables, including repetitions
and unused slots. [ComponentCompiler.lean](ComponentCompiler.lean) combines
any number of such blocks, handles empty products of solution sets, proves
the physical bounds for both transposes and gives exact and factor-two
witness inverses. [RelabelBlocks.lean](RelabelBlocks.lean) proves that a
bijective relabelling preserves the bounds. Its `move` theorem requires
the preprocessed and reordered input to have the corresponding truth
predicate.

The Python option `componentwise=True` is available on `build` and
`through_prefix` for Set Cover and Hitting Set. After normalization it
groups variables linked by common clauses. It handles components of at
most three variables, unate components of any size and implication cycles
in increasing variable-index order. It retains all free variables. It
rejects larger unsupported components unless an empty component already
settles the product. The defaults and registered paths are unchanged.
The table search is a constant independent of input size, cached per
arity. No whole-formula truth table is built for a large product.

A larger example repeats the two-variable formula above on 5,000 pairs,
with the variables interleaved. It has 2⁵⁰⁰⁰ assignments. The following
checks the dimensions without enumerating them.

```python
k = 5000
p = CNF(2*k, tuple((i, sign*(i+k)) for i in range(1, k+1) for sign in (-1, 1)))
plain = build(p, HITTING).target.size
exact = build(p, HITTING, componentwise=True).target.size
tagged = build(p, HITTING, componentwise=True, contract="strict_division").target.size
assert (plain.sets, plain.incidences) == (20000, 40000)
assert (exact.sets, exact.incidences) == (10000, 15000)
assert (tagged.sets, tagged.incidences) == (10001, 15002)
```

Lean checks the component plans and their composition. Correspondence with
Python's automatic detection of components, index maps and emitted bytes
is tested on finite data. The proof does not certify the Python interpreter.

## SAT to Dominating Set

There are two truth vertices per variable. A clause vertex has one edge
to each truth vertex that makes its clause true. There are no inter-block
edges or clause-to-clause edges. At least one vertex in each variable
block has no external neighbor. Both truth vertices dominate their entire
block as singletons.

| Mode | Block | Vertices | Edges | Budget | Count |
| --- | --- | ---: | ---: | ---: | --- |
| Decision | Triangle | 3n + m | 3n + L | n | May vary by assignment |
| Exact | Diamond | 4n + m | 5n + L | n | Original |
| Strict division | Diamond and one detached edge in total | 4n + m + 2 | 5n + L + 1 | n + 1 | Twice original |

Every block requires one selection. No clause vertex can be selected.
The decision decoder reads the true slot, defaulting the private choice
to false. On x ∨ y the three assignments have respectively 2, 2 and 1
preimages for words 01, 10 and 11. No integer divisor works. The diamond
requires the truth vertices to be the **only** singleton dominators.
Two nonadjacent private vertices enforce this constraint. The detached
edge in strict mode requires one selection and has exactly two choices.

The triangle and diamond attain minimum order and internal edge count
under the respective block requirements. For strict division, a separate
single-pick component with two distinct allowable choices needs at least
two vertices and one edge. The clause comparison allows simple signed
tests justified by mutual single-row implication after normalization.
With the shared critical-assignment hypothesis, it allows any equivalent
CNF on those variables. Each test costs one vertex and one edge per
distinct literal. Other graph architectures and interacting tags remain open.

[Decision specialization](triangle.py) reuses the numbering, wiring and
edge-count arguments from the existing diamond modules. The generated
Lean source replaces the singleton proof and decoder argument. The checker
rebuilds the specialization, audits the declarations and hashes the exact
generated input. [Strict bijection](DominationTag.lean) ·
[Graph costs](DominationCosts.lean).

## Validation

Run from the repository root with the pinned audited Lean library available.

```text
python -Bm np.research.paired_cover.verify
python -Bm unittest np.tests.test_paired_cover
```

The focused audit checks 139 declarations and compares the physical
outputs on 750 formulas in Lean and Python. It covers the empty universe,
empty clauses, tautologies, duplicate and complementary literals, wide
clauses, all 256 signed ternary cube subsets and free variables. It checks
5,236 complete target inventories on the small formulas and 792 more
on positive and negative boundaries through all 132 eligible prefixes.
The component compiler adds 2,332 complete target inventories on 278
truth tables and 305 products. These include all 256 ordered products
of two two-variable truth tables and 49 selected three-by-three products.
All 5,228 assignment and tag comparisons agreed. On the input CNFs
formed by forbidding each rejected assignment with a full-width clause,
the component compiler gave a smaller universe or fewer incidences than
the ordinary paired Set Cover encoder on 231 of 278 tables and 252 of 305
products. Neither coordinate increased. These rates describe only the tested fixtures.

The independent census enumerates all 65,536 families of distinct
supports over the four labelled choices for two variables. These induce
168 coverage predicates and 114 predicates at budget two. Among the 512
subsets of the nine possible simple nontautological clauses, 309 normalize
to unate tapes. Exactly 311 have repair certificates and exactly those
311 attain the three budgeted minima for this construction.

The [three-variable census](census.py) visits 15,936 antichains of simple
nontautological clauses spanning all 256 truth tables. For each desired
selection predicate, only minimal valid tests need be considered. A test
may be strengthened until deleting another member rejects a valid word.
Every maximal rejected selection must miss a test. A memoized set cover
search on these requirements minimizes each cost independently. Of 284
simultaneous optima, 228 admit repairs. Of the other 56, a disjoint
test charge proves the row bound for 48. The remaining eight accept
exactly two complementary assignments
and satisfy the isolated-model theorem. This census is a finite Python
result. The packing example and the isolated-model theorem are checked
separately in Lean.
