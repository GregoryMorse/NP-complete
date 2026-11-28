# Registered CSP-to-CNF variants

The reverse compiler models the four registered C09 reductions from
finite and binary CSP into SAT and 3SAT. Source domains are lists of
distinct nonnegative labels. Each normalized table uses distinct
scope coordinates, duplicate-free rows of the declared arity, and
values drawn from the corresponding domains. Empty declared domains
and empty allowed tables are part of the source format.

## Witness maps and layout

A label index is represented by one true bit in its own contiguous
block of declared Boolean variables. The offsets follow the order of
source domains and the lengths of all preceding blocks. Each block
uses one positive clause and the pair exclusions in index order.
The SAT witness decoder selects the unique true bit and returns its
original label, including gaps and wide integer values.

Each remaining nontrivial table has a conjunction per permitted row
and one disjunction of the row outputs. The conjunction uses the
same left-to-right AND chain as the registered encoder. A long
positive clause in the 3SAT variant uses the established functional
OR-prefix compiler at the point where the clause is emitted. The
concrete order is domain clauses first, then the active tables in
source order. Functions on the full base bit vector determine every
emitted helper. Both ordinary witness inverses are proved.

An empty domain or an empty allowed table gives the zero-variable
false CNF. A full table is recognized by comparing its row count
to the product of its scoped domain sizes. Typing and distinctness
prove that equality means every domain tuple is present. The proof
uses a finite enumeration of this product. The compiler tests its
cardinality without enumerating it.

## Parameters

Write \(n\) for the number of domains and \(d_i\) for their sizes.
For active table \(j\), let \(s_j\) be its scope size and \(t_j\) its
row count. Active tables are the non-full tables after the early
false test. Define

\[
D=\sum_i d_i,\quad
P=\sum_i\binom{d_i}{2},\quad
G=\sum_j t_j(s_j-1),\quad
S=\sum_j t_j .
\]

Let \(A\) be the number of active tables. For SAT, \(E=0\).
For 3SAT, \(E=\sum_i(d_i-3)_++\sum_j(t_j-3)_+\).
The exact destination coordinates are

| Coordinate | Ordinary branch |
|---|---|
| Variables | \(D+G+E\) |
| Clauses | \(n+P+A+3G+3E\) |
| Literal occurrences | \(D+2P+S+7G+6E\) |

The false branch gives \((0,1,0)\). With empty maxima taken as zero,
the SAT width is the maximum of the domain sizes, the active row
counts, and three when the AND-gate budget is positive. The 3SAT
width is that maximum capped at three. Lean proves the closed
source-coordinate formulas for variables, clauses and occurrences and
the 3SAT width bound. Replay also checks the exact width and Python
clause order. [Source-coordinate size proof](../../formal/NPFormal/CSP/CSPCNFCosts.lean).

## Optimality of a retained one-hot domain block

An isolated domain of size \(d\) uses exactly \(d\) declared one-hot
bits. Among formulas over those bits that recognize exactly-one
pointwise, the pairwise layout simultaneously minimizes the clause
count \(1+\binom{d}{2}\) and literal count \(d+2\binom{d}{2}\).
The zero word forces a positive clause with every bit present. A
two-true word forces a clause containing both corresponding negative
literals, since each singleton is accepted. Distinct pairs force
distinct clauses. Arbitrary signs, duplicates and clause widths are
allowed in this class. Every correct formula has exactly \(d\) models,
so a positive domain excludes a strict factor. The empty domain has
one empty clause and zero models. The class fixes the coordinate
representation and allows each domain block to be considered in
isolation. Helper-using blocks and whole-reduction comparisons are
open. [Lean minima and count formula](../../formal/NPFormal/CSP/OneHotBounds.lean).

## Composition and replay

The ordered hidden-variable refinement emits the binary constraints
where the wide source table appeared, with tuple rows in numerical
lexicographic order. The proof transports the witness maps along
the table permutation and the row sorts. The typing lemmas show that
the SAT-to-table and finite-to-binary table maps meet the reverse
compiler's source conditions directly. The hidden-layout formulas
record domain lists and every emitted scope and tuple count. This
also gives a concrete payload formula with declared value widths.

The [canonical receipt](../../formal/verification.json) covers the
reverse compiler, ordered hidden layout, typing refinements and
stronger OR star bound. Replay checks 608 reverse-compiler profiles,
including complete target enumeration on 280 profiles and 2,218
ordinary source-to-target inverse pairs. The ordered hidden layout
matches the exact table and tuple order of Python on 264 profiles.
The outbound route batch checks another 30 composition profiles.
The [standalone receipt](cnf_verification.json) records the earlier
staged audit.

[Typed reverse compiler](../../formal/NPFormal/CSP/CSPCNF.lean) ·
[Table typing](../../formal/NPFormal/CSP/TableTyping.lean) ·
[Ordered layout](../../formal/NPFormal/CSP/OrderedHidden.lean) ·
[Hidden layout size formulas](../../formal/NPFormal/CSP/HiddenAccounting.lean).

```powershell
python np/formal/verify.py
python -m np.research.finite_tables.verify_cnf
```
