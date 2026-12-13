# A direct 3SAT to indexed Exact Cover compiler

The [opt-in compiler](routes.py) replaces X01 after a fixed exact
prefix. Every declared variable has two indexed rows and one element
that belongs to both. Selecting one of these rows writes the bit. A
private row is an extra Boolean choice in the cover mask. A column is
an element that must be covered exactly once.

```python
from np.families.exact_cover import count
from np.model import CNF
from np.reductions import recover_count
from np.research.exact_cover_columns.tiles import routes

p = CNF(3, ((1, 2, 3),))
d = routes.build(p, contract='decision')
r = routes.build(p)
t = routes.build(p, contract='strict_division')
assert [count(v.target) for v in (d, r, t)] == [8, 7, 14]
assert recover_count(t, 14) == 7
```

## From equations to sets

Let x, y and z denote the truth values of the signed literals in a
normalized ternary clause. In the equations below, a through f are
private row bits. Each summand places the corresponding row in that
column. A complemented input uses the other member of the variable
pair. All sums are over integers.

| Decision | Exact |
| --- | --- |
| x + a + c = 1 | y + a + c = 1 |
| (1 − y) + a + b = 1 | z + a + d = 1 |
| (1 − z) + c + d = 1 | (1 − x) + a + b = 1 |
| | (1 − z) + c + f = 1 |

The decision equations have two covers at 011 and one at each of
the other six satisfying words. The encoder chooses a first when
there is a tie. The exact equations force a = (1 − y)(1 − z).
Indeed a can be one only if y and z are both zero. If both are
zero and a is zero, the first equation forces c to one, violating
the last equation. Once a is known, the other rows are forced and
the third equation rejects 000. [Lean checks both truth tables](TileClause.lean).

A binary clause uses (1 − x) + (1 − y) + a = 1. A unit uses x = 1.
Normalization removes tautologies, repeated literals and duplicate
clauses. An explicit empty clause takes priority and gives one
uncoverable element and no rows in all modes. The empty conjunction
retains every declared variable. An ordinary cover is an indexed
Boolean mask, including bits for duplicate and empty rows.

## Exact size and comparison

Let n count variables and u, b, t count the remaining unit, binary
and ternary clauses. For a live formula the output has these sizes.

| Mode | Rows and witness bits | Universe elements | Incidences |
| --- | ---: | ---: | ---: |
| Decision | 2n + b + 4t | n + u + b + 3t | 2n + u + 3b + 9t |
| Exact | 2n + b + 5t | n + u + b + 4t | 2n + u + 3b + 12t |
| Strict division | 2n + b + 5t + 1 | n + u + b + 4t | 2n + u + 3b + 12t |

Strict division adds a single empty row to the entire live instance.
It contributes a selectable bit even when the universe is empty.
Every assignment then has two covers. Exact is the smaller counting
choice and the default. The other modes require explicit selection.
The compiler is linear in the variable and clause counts after sorting
and normalization. Each incidence uses the usual zero-based element
identifier width max(1, bit_length(universe − 1)).

For one ternary clause the incremental cost excludes the variable pairs.

| Construction | Rows | Elements | Incidences |
| --- | ---: | ---: | ---: |
| Registered X01 | 7 | 7 | 34 |
| [Cheaper orientation with tuple blocks](../README.md) | 7 | 4 | 19 |
| [Occurrence subsets with clause marker](https://pottonen.kapsi.fi/di.pdf#page=36) | 7 | 4 | 22 |
| Three-port exact | 5 | 4 | 12 |
| Three-port decision | 4 | 3 | 9 |

The subset construction uses one row per nonempty subset of three
occurrences. Its seven marker contacts, twelve subset contacts and
three input contacts account for the 22 incidences. The decision
equations coincide with the pattern in [Proposition 4.1](https://arxiv.org/pdf/1808.02821v6#page=9)
after relabeling. See [RR058 and RR117](../../../RESEARCH_RESULTS.md).

## Scope of the lower bounds

The [comparison](TileMinimum.lean) fixes the variable pairs, markers
and independent clause blocks. Unit and binary blocks allow arbitrary
positive exact-cover tests on the available ports and private rows.
Each ternary block has three distinguished elements, one per input.
Each touches one polarity of that input and at least two distinct
private rows. All additional elements have at least three contacts.
The row and element arguments themselves allow smaller additional
tests. The incidence argument uses the degree restriction. Auxiliary
labels cannot be shared across clauses. Tests using many rows are
allowed. Different prefixes and total bit length are outside the claim.

After subtracting the input contributions, a ternary block must tile
seven of the eight possible three-bit demands. Column order makes the
missing demand one of 000, 100, 110, 111. Thus 010 and 001 must each
be available as singleton tiles. Lean uses this ordering explicitly.

* [Projection and four rows](TileFour.lean). If 100 is available too,
  four rows leave only one extra tile. The two-contact requirement
  forces it to be 111. The other demands then have fixed singleton
  tilings. Three accepted corners force the missing corner because
  every additional column is a linear equation. If 100 is absent,
  the tiles 110 and 101 are required. The same argument forces two
  tilings of 111. This rules out exact counting with four rows.
* [Number of elements](TileElements.lean). With only the three
  distinguished elements, either every demand can be tiled or the
  full demand has more extensions than the empty demand. This holds
  for arbitrarily many helper rows.
* [Uniform multiplicity](TileStrict.lean). For a constant factor
  greater than one, at most five helpers force two extensions of
  010 or 001 to differ on only one bit. Closure under the linear
  equations lets that bit switch on every satisfying assignment.
  Removing the free bit gives an exact instance on at most four
  helpers, a contradiction. A local multiplier therefore costs at
  least six rows. Any disjoint component with two distinct masks
  also needs at least one row.
* [Short clauses](TileShort.lean). Tests of degree at most two
  preserve the bitwise parity of three witnesses. A binary OR fails
  this closure. One test of degree at least three is necessary.
* [Formula costs](TileMinimum.lean) and [attainment](TileRealize.lean).
  Each clause pays its own lower bound. Strict competitors can put
  a uniform multiplier inside any clause or use an independent tag.
  At least one multiplier must be strict. The proof compares these
  local contracts even when the actual clauses overlap. Counts
  correlated through shared helper rows or through only the globally
  reachable input words are outside the class.

## Verification

[TileMatrix](TileMatrix.lean) relates the element lists to the
indexed matrix and its actual incidence count. [TileFormula](TileFormula.lean)
and [TileCodec](TileCodec.lean) prove the full witness laws.
[TileRoutes](TileRoutes.lean) covers the empty-clause shortcut,
count recovery and composition after any exact 3SAT prefix.

The [focused report](../../../results/cover-tiles-lean.json) audits
103 Lean declarations. It compares all row sets, sizes and witness
maps on 269 Python and Lean inputs across three modes, including all
256 subsets of the eight signed ternary clauses. The 47 registered
routes have 282 complete positive and negative inventories. This is
finite evidence of Python correspondence. The Lean results hold for
all inputs in the stated class.

The [independent search](../../../tests/test_cover_tiles.py) enumerates
1,287 multisets of up to five helper signatures. It tests 6,304
additional columns on the 39 viable shapes. This bounded search
complements the general Lean lower bounds.

```sh
python -m unittest np.tests.test_cover_tiles np.tests.test_cover_tiles_context
python -m np.research.exact_cover_columns.tiles.verify
```
