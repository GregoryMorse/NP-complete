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
inventory comparisons across three modes. The end-to-end compiler has
a mathematical proof and finite tests. Full Lean verification and
route promotion remain open. The existing atlas is unchanged.
