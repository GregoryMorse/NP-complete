# Positive exact-one SAT with a choice of variable polarity

For three-literal SAT as a starting point, the [clause layout study](TERMINALS.md)
shows when a choice of four-row gadgets can eliminate the entire bank.

The [optional compiler](routes.py) flips a variable precisely when it
occurs only negated. It then uses the registered B04 allocator to turn
the remaining negative occurrences into positive literals. An input
appearing with both signs needs a complement regardless of the flip.
The transformation keeps unused inputs and their witness bits.

For example, exactly one of ¬a, ¬b, ¬c has three solutions. Replacing
all three inputs by their complements gives a single positive triple on
three variables. The registered layout uses eight variables and five
triples. Both have three solutions. In the compact layout, adding a
fourth variable outside the triple gives six solutions.

## Size and counts

Let n count all input variables and m all ordered source triples.
Let r count distinct variables used with both signs and let h equal
one for r > 0 and zero otherwise.

| Contract | Variables | Triples | Target models per source model |
| --- | ---: | ---: | ---: |
| Decision or exact | n+r+2h | m+r+h | 1 |
| Strict division | n+r+2h+1 | m+r+h | 2 |

The target has three literal occurrences per triple. Each variable
identifier takes max(1, bit_length(target variables)) bits in the
repository convention. The strict layout is a comparison point.
The exact layout is always smaller for recovering counts.

Use `build(p)` for the default bijection or pass
`contract='decision'` or `contract='strict_division'`. The first
retains the bijection. The last uses the trailing variable as the
tag. `through_prefix(prefix, contract=...)` accepts a bijective route
into signed 1-in-3SAT. The registered B04 map stays unchanged.

## Comparison class

* Keep one wire for each declared input and allow either polarity per
  wire. Substitute literals in place in all original triples.
* Give each distinct label still appearing negatively its own complement.
  Add arbitrary positive exact-one guards on inputs, complement wires
  and auxiliary wires. Repeated positions are allowed.
* For every input word the guards alone must admit its intended
  complements and exclude any incorrect complement. Auxiliary values
  may depend on the input. For strict division every input must have
  at least two guard extensions. The lower bound allows these counts
  to vary. The construction attains the uniform factor two.

The result excludes simplifying or removing source clauses, combining
input labels, using the clauses themselves to implement a complement,
and changing a preceding reduction. It imposes the same guard conditions
even on inputs rejected by the source clauses.

## Why the bounds hold

[BankPhase](BankPhase.lean) proves that flipping labels used only
negatively leaves just the r mixed labels needing complements, the minimum
over all choices of phases. The operation is its own witness inverse.
It composes with the [dense allocator](../exact_one_reverse/ExactOnePositiveIndex.lean).

Fix any competing polarity choice with j > 0 negative labels. Both
endpoints of every complement pair must appear in the guards. Otherwise
flipping a missing endpoint would go undetected. On the all-zero and
all-one input words, each occurrence of an input or its complement is
true exactly once across the two words. One guard can contain at most
two such occurrences, since it must accept both words.

Now assign zero to all inputs and complements and one to all
auxiliaries. This violates the complement rule. Every row with two
data positions and one auxiliary accepts this assignment. So at least
one guard has at most one data position. Covering the 2j endpoints
requires j+1 or more rows. [BankCapacity](BankCapacity.lean) proves
this even if the two constant inputs use different auxiliary values.

[BankReferences](BankReferences.lean) analyzes a guard rejecting that
assignment. With zero or one auxiliary, the guard cannot accept both
constant input words. With just two, at least one of the two words
has at most one auxiliary assignment. Thus j > 0 needs two auxiliaries
for decision or exact counts and at least three for strict division.
If j = 0, no guards are needed and strict division needs only one free
bit.

To attain the bounds when r > 0, use the row (F,F,T), forcing F false
and T true. Add one row (x, complement of x, F) for each mixed label.
[BankMinimum](BankMinimum.lean) proves simultaneous bounds for the
actual output dimensions. [BankTags](BankTags.lean) checks a free
variable on the numbered target, the two witness inverses and the count
identities after any fixed bijective prefix.

## Verification

Run `python -Bum np.research.positive_bank.verify` with the pinned
Lean installation. The [report](../../results/positive-bank-lean.json)
records the declaration audit, input hashes and finite Python replay.
The replay compares 8,910 layouts on 4,455 formulas, their complete
source solutions, the exact images and both tagged images and inverses.
The Python tests independently enumerate all target assignments.
The exact map reduces both variable and row counts on 1,440 formulas.

The guard census covers 140,103 tapes up to j+1 guards for one or two
inputs, one to two distinct complements within those inputs and zero
to three auxiliaries. Permutations within and between rows and duplicate
whole rows have no effect on models. The census allows repeated labels
within each row. The registered route comparison checks 294 complete
target inventories across 49 paths, two boundary polarities and three
contracts. A universal correspondence proof for the Python implementation
remains open.
