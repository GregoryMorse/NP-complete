# A uniform counting lower bound for signed NAE at every width

For $k≥3$, any isolated gadget encoding OR on $k$ distinct retained
input bits with one reference and a positive uniform multiplicity
requires **at least $k+1$ signed NAE triples**. Repeated literals,
either sign, arbitrarily many helpers and unrestricted reuse of helpers
are allowed. The raw multiplicity must also be even.

| Input width | Minimum for decision | Lower bound for uniform counts | Known construction here |
|---|---:|---:|---:|
| 2 | 1 | 1 | 1 |
| 3 | 2 | 4 | 4 |
| 4 | 3 | 5 | 7 |
| 5 | 4 | 6 | 10 |
| $k≥3$ | $k-1$ | $k+1$ | $3k-5$ |

The last column counts rows in the compact exact chain with a pinned
reference. Freeing the phase doubles its count. The new lower bound
applies even when the candidate rearranges the entire clause, with
no fixed prefix or decomposition into gates. At width four the
question of five versus six versus seven is open here. The theorem
does not apply to sharing private variables between clauses, recoding
the input bits or merely preserving a total count without preserving
individual fibers.

## Stronger statement on the boundary

Let $n=k+1$. A boundary word is **mixed** if its bits include both
values. Use a list of private states $W$, allowing repetitions. Each
literal may be a signed boundary coordinate or any Boolean function
of the state. Each row is an NAE triple. For every mixed word require
exactly $q>0$ accepting list entries and for either constant word
require none. Then at least $n$ rows are necessary.

This version is sharp. Take one private state for each mixed boundary
word $w$ and the $n$ tests $(x_i,¬w_i,¬w_i)$. A word $x$ passes exactly
when it equals $w$. [WidthSharp](WidthSharp.lean) checks this example.
Restricting the alphabet to mixed words is free only in the abstract
model. Ordinary independent Boolean helpers range over the full cube.

## Proof

**Reduce the rows.** A row involving only boundary coordinates must
hold on all mixed words. Since there are at least four coordinates,
every choice of its at most three coordinates extends to a mixed word.
Thus the row is always true. Rows with at most one boundary coordinate
may use any unary test depending on the state. Each remaining row
on distinct ports $i,j$ has the form

$$x_i ≠ (x_j ⊕ t) \quad\text{or}\quad x_i ≠ p(w).$$

Here $t$ records the relative signs and $p$ includes the first
literal's sign. Call a pair *free* when the first comparison succeeds.
These rows accept every state. [WidthAtoms](WidthAtoms.lean) proves
the translation, including aliases and all permutations of the slots.

**Find a direction.** Choose a word $x$ maximizing the number of free
pairs. Assign one Boolean check on a proposed word $y$ per row.

- For a unary test at $i$, record $y_i$.
- For a free pair at $i,j$, record $y_i⊕y_j$.
- For every other pair, record $y_i$.

With fewer than $n$ rows two distinct words have the same checks.
Let $d$ be their XOR. Switching from $x$ to $x⊕d$ preserves every
free pair. No other pair can become free by maximality. Consequently
every unary position is fixed and in each pair either both endpoints
are fixed or both move and the pair is free at $x$. This is
[WidthDirection.direction](WidthDirection.lean). It is an existence
argument and makes no running-time claim about maximizing the score.

**Compare fibers.** Choose a moved coordinate. A word with just that
bit set has a witness, while all-zero has none. Some row distinguishes
them, so some pair $i,j$ has both ends moved. Pick two other coordinates
$a,b$ and start from the word that is true just at $a$.

Keep the fixed coordinates of this starting word. On the moved
coordinates use the chosen maximizing word $x$. Every private state
that worked anywhere with these fixed coordinates works at this
center because all affected pairs are free there. In particular
the center has a witness and must be mixed. For any mixed word in
the same subcube, the corresponding witness list is contained in the
center's list. Positive uniform counts force equality, entry by entry.

Choose a center witness $w$. Return to the starting word and set
$x_i=p(w)$ and $x_j=p(w)⊕t$. This preserves the fixed coordinates
and keeps $a,b$ different, so the resulting word is mixed. The chosen
row now fails on $w$, contradicting equality. [WidthBound](WidthBound.lean)
proves the inclusion, equality and contradiction. This step explains
the exception at width two, where there need not be two spare ports.

**Return to signed OR.** With the reference pinned to false, the mixed
words are precisely the satisfying assignments to the disjunction.
Complementing every bit is a bijection on private assignments and
preserves signed NAE. The same counts therefore hold on the opposite
phase. In the raw convention decoding is relative to the reference.
The two phases have equal counts, so the raw divisor is twice the
pinned one. [WidthPinned](WidthPinned.lean) proves both transfers for
ordinary signed helpers and, more generally, private signals that
invert on complement.

## Evidence

Run `python -m np.research.nae_reverse.width.verify` from the repository
root. The [receipt](../../../results/nae-width-lean.json) records the
Lean source closure and comparisons of ordinary Python counts with Lean
in both phases. The tests include split chains, all signs at width
three, repeated arguments, contradictory rows and private-only rows.

An independent check extends the [ternary identity method](../fibers/README.md)
to four input bits. Among 20,475 four-row families, 19,425 miss a
required word and 1,050 force an additive identity incompatible with
uniformity. The universal proof needs no finite search over layouts.

The result strengthens the previous [decision and counting gap](../../../SAT_NAE.md)
from $k$ to $k+1$ for uniform multiplicity. Publication priority of
the stronger bound remains open.
