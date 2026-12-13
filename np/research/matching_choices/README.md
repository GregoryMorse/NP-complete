# A seven-triple clause for perfect three-dimensional matching

This [opt-in compiler](routes.py) takes signed or positive exact-one
clauses with three occurrences each. It replaces the clause portion
of [SM10](../../SET_MATCHING.md). Use `build(p)` for a bijection,
`build(p, contract='decision')` to omit unused variables or
`build(p, contract='strict_division')` for exactly twice as many
matchings. The exact construction is the smallest counting choice
among these three. The strict version is provided for comparison.

## The interface

Each occurrence i has a private Y coordinate and two possible Z
coordinates. The variable's value chooses Z = i for true and
Z = next(i) for false in the cyclic list of its occurrences.
The sign then determines the truth value of this *literal*.
A clause has three private X coordinates. Each indicated choice
gives one triple with the corresponding Y and Z.

| Clause position | X if false | X if true |
| --- | --- | --- |
| First | 1 | 0 |
| Second | 1 or 2 | 0 |
| Third | 2 | 0 |

All three X coordinates must be used. Exactly one literal therefore
takes 0. The remaining two take 1 and 2 in position order. This is
forced even if one of them is the middle position. The three accepted
patterns give X words (0,1,2), (1,0,2) and (1,2,0).

All Y coordinates must be used once. For a variable appearing twice
or more, covering each Z coordinate once equates its current and
previous occurrence values. Thus one Boolean value is shared by the
entire cycle. A single occurrence has the same Z for both values,
but choosing 0 or a nonzero X distinguishes the two. The argument
also covers repeated and opposite literals in a clause.

For strict division use {1,2} for **all** false positions of just
the first clause. The order of its two false coordinates is now a
free binary tag. The other clauses remain deterministic. For no
clauses the tag uses an extra copy of the isolated variable block.
Each unused bit uses two fresh coordinates per part and four triples
with local labels (0,0,0), (1,1,1), (0,1,1), (1,0,0). Only the first
pair and the last pair are perfect. Decision omits such blocks.

## Lower bounds

Competitors keep the Y and Z occurrence interface, use three private
X coordinates, and give *any* subset of X to each of the six
position and truth pairs. At each of the eight truth patterns count
the permutations of X permitted by its three active subsets. All
three one-true patterns must work and every other pattern must fail.

Every subset must be nonempty since every port occurs in a required
pattern. Six triples would make all subsets singletons. Each pair of
false positions co-occurs in some required pattern, so their fixed
coordinates must be different. The three false positions would then
give a forbidden all-false matching. Thus seven is necessary even
for decision. The table above attains it exactly.

With two distinct permutations at least two active positions have
multiple available coordinates. With eight or fewer triples at most
two of the six subsets can have size above one. Both would have to
be active in every required pattern, but each port is absent from
at least one such pattern. This proves the strict lower bound of
nine for one clause, allowing any integer factor above one. The
first-clause variant attains it with factor two.

The [finite check](../../tests/test_matching_choices.py) independently
classifies all 2^18 tables including empty subsets and overlaps.

| Triples | Tables accepting exactly the three required patterns | Positive multiplicities |
| --- | --- | --- |
| 7 | 18 | All one |
| 8 | 18 | Both one and two occur |
| 9 | 3 | All two |

The eight-triple cases illustrate why counting a single positive
input cannot certify a uniform division rule. A local optimum assumes
all eight patterns are tested at the interface even when a particular
formula only allows some of them. The proof does not cover shared
clause coordinates or replacing the occurrence cycles.

## Sizes and verification

For m clauses and A unused bits set U = A in exact mode, U = 0 for
decision, and U = A + [m=0] for strict division. Then each part has
q = 3m+2U elements. There are t = 7m+4U triples, plus two triples
when strict and m > 0. The perfect threshold is q. The witness has
t bits, with 3t incidences. Coordinate storage costs
3t × max(1,bit_length(q−1)) bits. The signed threshold width is
the usual repository width for q. Construction and both witness maps
take linear object work in variables and occurrences.

[Clause.lean](Clause.lean) checks both lower bounds for arbitrary
lists of coordinates, verifies that the six permutations are distinct
and complete, and counts every local truth pattern in both constructions.
Run `python -Bum np.research.matching_choices.verify` with the pinned
Lean installation for the [focused audit](../../results/matching-choices-lean.json).
For just the Python checks run
`python -Bum unittest -v np.tests.test_matching_choices`.
The tests compare source assignments with complete target inventories
from Algorithm X and use independent coordinate permutations for
q ≤ 4. They include every ordered pair of signed clauses on two
variables, all single signed clauses on three variables and positive,
unused, repeated and empty cases. These 4,383 formulas give 13,149
inventory comparisons across three modes. For the same inputs the Lean
replay checks ordered triples, the full target membership masks and the
decoded assignments and tags against Python. This comparison establishes agreement on
these inputs. A universal correspondence proof remains open.

## What Lean proves for arbitrary formulas

[CompactLayout.lean](CompactLayout.lean) enumerates legal occurrence
and free-bit rows. It proves distinctness of the numbered triples and
the two size formulas. [CompactRows.lean](CompactRows.lean) relates
ordinary Boolean membership masks to those rows in both directions.
A full Y coordinate picks one color per occurrence. Each independent
binary component also has a unique decoded bit.

[CompactAxes.lean](CompactAxes.lean) proves that a full X coordinate at
every vertex is equivalent to a permutation of the three colors in each
clause. The Z conditions force variable choices to agree around each
occurrence cycle. [CompactPalette.lean](CompactPalette.lean) recovers
the literal truth values and the optional tag from those permutations.
[CompactWitnesses.lean](CompactWitnesses.lean) proves both inverses on
the actual target masks. It handles decision projection, arbitrary
unused bits and the spare tag for an empty formula.

[CompactContracts.lean](CompactContracts.lean) provides the decision
map, the bijection, the equivalence to source solutions paired with
a two-valued tag, and the multiplication and division laws. These
theorems compose with arbitrary fixed bijections on both sides.
They apply to signed and positive exact-one formulas.

## Whole construction minimum

[CompactMinimum.lean](CompactMinimum.lean) sums the lower bounds over
any number of independent tables. Each of the m clauses receives its
own three X coordinates. All tables must work on every local input.
Counting retains one independent binary component for each unused bit.
Competitors may add detached components with at least two solutions each.
They can choose any strict factor above one, provided it works for
**every independent combination** of one-true clause patterns.

If every table admits a pattern with exactly one extension, choose
one such pattern in each clause. Their product has one extension.
Therefore strict division without an extra detached component requires
at least one table with two or more extensions on all three accepted
patterns. That table costs at least nine triples. All others cost at
least seven. One nine-triple table meets this bound for m > 0. For
m = 0 an independent tag needs at least two vertices in each part
and four triples. The same lower bounds apply to each binary block.

The construction simultaneously minimizes part size q and row count t
under these conditions. It allows arbitrary subsets of colors at
the six local ports. Its scope excludes exploiting correlations between
clauses, sharing ports across clauses and combining unused bits into
one joint code.

## Reuse with fixed adapters

`through_prefix(prefix, endpoint, contract=...)` takes any bijective
prefix ending in signed or positive exact-one SAT. The prefix can be
the identity. The endpoint is one of the following fixed adapters.

| Endpoint | Output sizes |
| --- | --- |
| Perfect 3-dimensional matching | Three parts of size q, t triples |
| 3-dimensional matching | The same triples with threshold q |
| X3C | 3q elements, t sets, 3t incidences |
| Set Packing | 3q elements, t sets, 3t incidences, threshold q |

Each adapter preserves ordinary membership masks. The minima for q and
t transfer because the adapters use the same increasing size formulas
for every competitor. The atlas indexes this opt-in substitution only
on paths with checked exact identities or prefixes and the recorded
adapter signatures. The original SM10 registry entries remain available.
The audit exhausts the target witness sets on positive and negative
boundary examples across the three modes and all 148 paths.

## When clauses constrain each other

Suppose there is at least one clause and at least one source solution.
Keep the same local validity test on all eight patterns of each clause.
Fix the unused-bit blocks. Require a strict multiplier only on the joint
patterns that actually occur in solutions. For m clauses the
[Lean product theorem](CompactCorrelations.lean) gives sharp costs
for the clause tables alone.

| True positions across solutions | Minimum triples with a strict multiplier | Attained factor |
| --- | ---: | ---: |
| Some clause always has the same true position | 7m + 1 | 2 |
| Every clause has at least two possible true positions | 7m + 2 | 2 |

For the first line use a selective table at a forced position. True
literals still take 0. When false, that position can only take 1.
The other two positions can each take either 1 or 2 when false.
The table doubles precisely the selected pattern. It has eight rows.
The seven-row table suffices everywhere else.

For necessity, two different permutations disagree at two or more
positions. Giving a pattern more than one extension therefore needs
two of its three ports to have extra choices. Two different one-true
patterns share just one port. Doubling both needs at least three
extra choices above the six mandatory entries. A budget of 7m+1
can afford just one eight-row table and no nine-row table. That single
table must double the same position in every solution. The argument
even covers competitors that merely promise more than one extension
on each solution, without requiring that number to be constant.

For example, the positive clauses (a,b,c), (a,b,d), (c,d,e) force
c = d. The last clause then forces both false and e true. There are
two solutions, one with a true and one with b true. The 21-triple
exact construction has two matchings. A selective table at e gives
four matchings with 22 triples. Selecting a instead gives three
matchings, so division by two would be wrong.

The theorem takes the support of allowed patterns as a parameter.
It leaves open how to find forced positions efficiently. The ordinary
strict compiler keeps the unconditional 7m+2 rule. The selective
construction is checked at the table level in Lean. Its physical row
deletion is tested in Python on all candidate positions in 25,626
layouts plus the nine choices in the example. The independent census
also checks all 511 nonempty sets of joint patterns for two clauses.
Run `python -Bum np.research.matching_choices.verify_correlations`
to rebuild the [focused verification](../../results/matching-correlations-lean.json).
