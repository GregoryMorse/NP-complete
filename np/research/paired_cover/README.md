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
The strict free bit introduces a non-isolated direction, so the isolated
model proof alone gives no strict-mode minimum.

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

The focused audit checks 66 declarations and compares the physical
outputs on 750 formulas in Lean and Python. It covers the empty universe,
empty clauses, tautologies, duplicate and complementary literals, wide
clauses, all 256 signed ternary cube subsets and free variables. It checks
5,236 complete target inventories on the small formulas and 792 more
on positive and negative boundaries through all 132 eligible prefixes.
The comparison with Python is finite.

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
simultaneous optima, 228 admit
repairs. Of the other 56, a disjoint test charge proves the row bound for
48. The remaining eight accept exactly two complementary assignments
and satisfy the isolated-model theorem. This census is a finite Python
result. The packing example and the isolated-model theorem are checked
separately in Lean.
