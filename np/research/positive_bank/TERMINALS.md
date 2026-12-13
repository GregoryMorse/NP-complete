# When choosing a SAT layout requires solving another SAT instance

Consider source SAT with **exactly three** signed literals per clause.
A block has four exact-one triples and five private helpers. Each input
occurrence appears once, with its sign possibly reversed. Helpers are
always positive. The resulting signed formula then goes through the
[polarity compiler](README.md). These are the only layouts compared
here. The result gives no lower bound for unrelated SAT reductions.

Let a mask mark the original occurrences that the block negates.
A choice must be made separately for each clause. The first library
allows three masks, each with a single marked position. The second
allows all six nonconstant masks. Rotate the exceptional position
first and call the three original signed literal values x, y and z.
Write R for exactly one true argument. Each row of the following
table lists four constraints joined by AND.

| Mask after rotation | Constraints with private helpers a, b, c, d, e |
| --- | --- |
| 100 | R(y,a,b), R(z,a,c), R(b,c,d), R(a,¬x,e) |
| 011 | R(x,a,b), R(¬y,a,c), R(¬z,b,d), R(a,d,e) |

The first block is the compact binary chain with a flipped gate
output. The second is the earlier [four-row OR3 construction](../anchor_free_exact_one.md).
Both have a unique extension for each satisfying input and none for
the all-false input. [Local proofs](TerminalBlocks.lean) check all
truth values. [Indexed witnesses](TerminalPlan.lean) combine any number
of blocks while keeping the original assignment and private witnesses
in separate coordinates.

## Size and exact optimization criterion

After the masks are applied, let r count original variable labels
used with **both** signs. For n inputs and m clauses set h = [r > 0].
The positive exact layout has n+5m+r+2h variables and 4m+r+h triples,
with three occurrences per triple. The decision layout has the same
size and bijection. Strict division by two adds one unused variable.
The simultaneous minimum in this library is obtained by minimizing r.
[Cost order and zero-overhead theorem](TerminalCost.lean).

A set D of labels can contain every mixed label precisely when there
is a partial assignment on the other labels that satisfies the following
test independently in each original clause. Count already true literals
as t and unassigned occurrences as u.

| Library | Condition on each clause |
| --- | --- |
| Three masks | t ≤ 1 and t+u ≥ 1 |
| Six masks | t ≤ 2 and t+u ≥ 1 |

Every unassigned occurrence may choose its mark independently, even
two occurrences of the same split variable. This permission concerns
layout choices. The resulting SAT reduction still enforces the value
of each complement wire for every source assignment.

For necessity, choose phases making every unsplit printed literal
positive. On such labels, the phase assignment makes an original
literal true exactly when the block negated it. Marked unsplit
positions are therefore forced. For sufficiency, complete each
clause's mask with the free positions. An unsplit label now has a
single printed polarity wherever it occurs. [Lean characterization](TerminalChoice.lean)
and [budget theorem](TerminalPlan.lean).

At D empty this yields a direct equivalence on the original signed tape.
A floor layout exists exactly when the tape admits a solution to
**1-in-3SAT** in the first library or **NAE-3SAT** in the second. An assignment of the corresponding
problem gives all masks in one scan. Deciding whether a floor layout
exists for arbitrary input is as hard as the corresponding decision
problem. This explains why a small local search can leave a difficult
joint optimization. The layout certificate is independent of the
ordinary SAT witnesses preserved by the reduction.

## Example and use

For (x ∨ y ∨ z) ∧ (x ∨ y ∨ ¬z), the two exact-one requirements cannot
both hold. Setting x true and y,z false satisfies both NAE requirements,
so the masks 100 and 101 attain the floor. The smaller library needs
at least one mixed label. The two positive images have sizes (16,10)
and (13,8) in variables and triples, respectively. Both preserve all
six ordinary satisfying assignments.

```python
from np.model import CNF
from np.research.positive_bank import terminal

formula = CNF(3, ((1, 2, 3), (1, 2, -3)))
masks = terminal.phase_masks(formula, (True, False, False))
exact = terminal.build(formula, masks)
doubled = terminal.build(formula, masks, contract='strict_division')
```

[The compiler](terminal.py) checks explicit masks. It performs no
optimization search. A supplied phase assignment is optional. For
example, using the same single-mark mask everywhere always gives a
valid conversion, even if it misses the minimum. The empty conjunction
is supported. Other clause widths are outside this construction.

## Evidence

Run `python -Bum np.research.positive_bank.verify_terminal` to rebuild
the [audit](../../results/terminal-orientation-lean.json). It compares
the 48 mask and input combinations in Lean and Python. Python exhausts
all 1,296 combinations of an ordered signed clause on three variables
and a mask, then tests both counts for every mask pair on the example.
The independent budget comparison checks each of 47,905 multisets
of zero to three ordered signed clauses on two declared labels.

| Masks per clause | Minimum r = 0 | Minimum r = 1 | Minimum r = 2 |
| --- | ---: | ---: | ---: |
| 3 | 10,821 | 36,504 | 580 |
| 6 | 32,511 | 15,138 | 256 |

These totals refer only to that finite census. The Lean
proof of the indexed block layout and the dense positive-bank proof
are separate. The mapping from indexed blocks to Python's numbered
five-helper ranges has finite test evidence. This comparison adds no
new ordered pairs to the route atlas.
